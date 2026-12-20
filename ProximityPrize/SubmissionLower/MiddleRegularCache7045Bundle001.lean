import ProximityPrize.SubmissionLower.MiddleClosingRegularCache7045Bundle001
import ProximityPrize.SubmissionLower.MiddleClosingRegularCache7045Bundle002
import ProximityPrize.SubmissionLower.MiddleHighRegularCache7045Bundle001
import ProximityPrize.SubmissionLower.MiddleHighRegularCache7045Bundle002
import ProximityPrize.SubmissionLower.AnchorStatsTail7034
import ProximityPrize.SubmissionLower.PackedRankData7040Part002
import ProximityPrize.SubmissionLower.PackedRankData7040Part000
import ProximityPrize.SubmissionLower.PackedRankData7040Part001

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q0 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_68_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData385
def tailRank_68_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData99
theorem rank_eq_68_33 : buildWUTables 68 33 = (baseRank_68_33, tailRank_68_33) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_68_33
private theorem baseStats_68_33 : tailBase 68 33 = (41616, 1976658, 1629178, 101765094) := by decide +kernel
private theorem plateStats_68_33 : tailPlate 68 33 = (1224, 55267) := by decide +kernel
theorem groupStats_243_68_33 : statsWU 243 68 33 = (257040, 35475090, 11356170, 5866834470) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_68_33
theorem groupStats_244_68_33 : statsWU 244 68 33 = (258264, 35773746, 11411437, 5939706534) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_244_68_33
theorem groupStats_245_68_33 : statsWU 245 68 33 = (259488, 36073626, 11466704, 6013177134) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_245_68_33
theorem groupStats_248_68_33 : statsWU 248 68 33 = (263160, 36980610, 11632505, 6237204630) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)
theorem groupStats_250_68_33 : statsWU 250 68 33 = (265608, 37591386, 11743039, 6389593854) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)
theorem groupStats_251_68_33 : statsWU 251 68 33 = (266832, 37898610, 11798306, 6466707078) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)
theorem groupStats_258_68_33 : statsWU 258 68 33 = (275400, 40083450, 12185175, 7023875550) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)
theorem groupStats_259_68_33 : statsWU 259 68 33 = (276624, 40400466, 12240442, 7105982694) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)

def baseRank_68_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData386
def tailRank_68_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData106
theorem rank_eq_68_34 : buildWUTables 68 34 = (baseRank_68_34, tailRank_68_34) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_68_34
private theorem baseStats_68_34 : tailBase 68 34 = (41650, 1978375, 1631490, 101855075) := by decide +kernel
private theorem plateStats_68_34 : tailPlate 68 34 = (1225, 55335) := by decide +kernel
theorem groupStats_244_68_34 : statsWU 244 68 34 = (258475, 35803075, 11425785, 5944566075) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_244_68_34
theorem groupStats_245_68_34 : statsWU 245 68 34 = (259700, 36103200, 11481120, 6018096700) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_245_68_34
theorem groupStats_246_68_34 : statsWU 246 68 34 = (260925, 36404550, 11536455, 6092228800) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_247_68_34 : statsWU 247 68 34 = (262150, 36707125, 11591790, 6166964825) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_248_68_34 : statsWU 248 68 34 = (263375, 37010925, 11647125, 6242307225) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_249_68_34 : statsWU 249 68 34 = (264600, 37315950, 11702460, 6318258450) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_250_68_34 : statsWU 250 68 34 = (265825, 37622200, 11757795, 6394820950) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_251_68_34 : statsWU 251 68 34 = (267050, 37929675, 11813130, 6471997175) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_253_68_34 : statsWU 253 68 34 = (269500, 38548300, 11923800, 6628200600) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_258_68_34 : statsWU 258 68 34 = (275625, 40116300, 12200475, 7029620850) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_259_68_34 : statsWU 259 68 34 = (276850, 40433575, 12255810, 7111795075) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_263_68_34 : statsWU 263 68 34 = (281750, 41714925, 12477150, 7446874225) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_68_34
theorem groupStats_264_68_34 : statsWU 264 68 34 = (282975, 42038325, 12532485, 7532251825) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)

def baseRank_68_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData386
def tailRank_68_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData106
theorem rank_eq_68_35 : buildWUTables 68 35 = (baseRank_68_35, tailRank_68_35) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_68_35
private theorem baseStats_68_35 : tailBase 68 35 = (41650, 1978375, 1631490, 101855075) := by decide +kernel
private theorem plateStats_68_35 : tailPlate 68 35 = (1225, 55335) := by decide +kernel
theorem groupStats_244_68_35 : statsWU 244 68 35 = (258475, 35803075, 11425785, 5944566075) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_244_68_35
theorem groupStats_245_68_35 : statsWU 245 68 35 = (259700, 36103200, 11481120, 6018096700) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_245_68_35
theorem groupStats_246_68_35 : statsWU 246 68 35 = (260925, 36404550, 11536455, 6092228800) :=
  statsWU_of_cached (by decide) baseStats_68_35 plateStats_68_35 (by decide +kernel)
theorem groupStats_247_68_35 : statsWU 247 68 35 = (262150, 36707125, 11591790, 6166964825) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_247_68_35
theorem groupStats_248_68_35 : statsWU 248 68 35 = (263375, 37010925, 11647125, 6242307225) :=
  statsWU_of_cached (by decide) baseStats_68_35 plateStats_68_35 (by decide +kernel)
theorem groupStats_249_68_35 : statsWU 249 68 35 = (264600, 37315950, 11702460, 6318258450) :=
  statsWU_of_cached (by decide) baseStats_68_35 plateStats_68_35 (by decide +kernel)
theorem groupStats_250_68_35 : statsWU 250 68 35 = (265825, 37622200, 11757795, 6394820950) :=
  statsWU_of_cached (by decide) baseStats_68_35 plateStats_68_35 (by decide +kernel)
theorem groupStats_251_68_35 : statsWU 251 68 35 = (267050, 37929675, 11813130, 6471997175) :=
  statsWU_of_cached (by decide) baseStats_68_35 plateStats_68_35 (by decide +kernel)
theorem groupStats_256_68_35 : statsWU 256 68 35 = (273175, 39485425, 12089805, 6867169925) :=
  statsWU_of_cached (by decide) baseStats_68_35 plateStats_68_35 (by decide +kernel)
theorem groupStats_258_68_35 : statsWU 258 68 35 = (275625, 40116300, 12200475, 7029620850) :=
  statsWU_of_cached (by decide) baseStats_68_35 plateStats_68_35 (by decide +kernel)
theorem groupStats_259_68_35 : statsWU 259 68 35 = (276850, 40433575, 12255810, 7111795075) :=
  statsWU_of_cached (by decide) baseStats_68_35 plateStats_68_35 (by decide +kernel)
theorem groupStats_263_68_35 : statsWU 263 68 35 = (281750, 41714925, 12477150, 7446874225) :=
  statsWU_of_cached (by decide) baseStats_68_35 plateStats_68_35 (by decide +kernel)

def baseRank_68_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData386
def tailRank_68_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData106
theorem rank_eq_68_36 : buildWUTables 68 36 = (baseRank_68_36, tailRank_68_36) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_68_36
private theorem baseStats_68_36 : tailBase 68 36 = (41650, 1978375, 1631490, 101855075) := by decide +kernel
private theorem plateStats_68_36 : tailPlate 68 36 = (1225, 55335) := by decide +kernel
theorem groupStats_256_68_36 : statsWU 256 68 36 = (273175, 39485425, 12089805, 6867169925) :=
  statsWU_of_cached (by decide) baseStats_68_36 plateStats_68_36 (by decide +kernel)

def baseRank_68_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData386
def tailRank_68_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData106
theorem rank_eq_68_37 : buildWUTables 68 37 = (baseRank_68_37, tailRank_68_37) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_68_37
private theorem baseStats_68_37 : tailBase 68 37 = (41650, 1978375, 1631490, 101855075) := by decide +kernel
private theorem plateStats_68_37 : tailPlate 68 37 = (1225, 55335) := by decide +kernel
theorem groupStats_256_68_37 : statsWU 256 68 37 = (273175, 39485425, 12089805, 6867169925) :=
  statsWU_of_cached (by decide) baseStats_68_37 plateStats_68_37 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q1 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_69_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData387
def tailRank_69_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData85
theorem rank_eq_69_31 : buildWUTables 69 31 = (baseRank_69_31, tailRank_69_31) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_69_31
private theorem baseStats_69_31 : tailBase 69 31 = (43056, 2074384, 1700096, 108364256) := by decide +kernel
private theorem plateStats_69_31 : tailPlate 69 31 = (1248, 56944) := by decide +kernel
theorem groupStats_150_69_31 : statsWU 150 69 31 = (145392, 13280176, 6369504, 1392732224) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_151_69_31 : statsWU 151 69 31 = (146640, 13468624, 6426448, 1421187872) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_152_69_31 : statsWU 152 69 31 = (147888, 13658320, 6483392, 1450021664) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_153_69_31 : statsWU 153 69 31 = (149136, 13849264, 6540336, 1479236096) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_154_69_31 : statsWU 154 69 31 = (150384, 14041456, 6597280, 1508833664) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_155_69_31 : statsWU 155 69 31 = (151632, 14234896, 6654224, 1538816864) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_155_69_31
theorem groupStats_156_69_31 : statsWU 156 69 31 = (152880, 14429584, 6711168, 1569188192) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_156_69_31
theorem groupStats_157_69_31 : statsWU 157 69 31 = (154128, 14625520, 6768112, 1599950144) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_157_69_31
theorem groupStats_158_69_31 : statsWU 158 69 31 = (155376, 14822704, 6825056, 1631105216) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_159_69_31 : statsWU 159 69 31 = (156624, 15021136, 6882000, 1662655904) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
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

def baseRank_69_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData388
def tailRank_69_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData93
theorem rank_eq_69_32 : buildWUTables 69 32 = (baseRank_69_32, tailRank_69_32) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_69_32
private theorem baseStats_69_32 : tailBase 69 32 = (43263, 2084984, 1713844, 108927874) := by decide +kernel
private theorem plateStats_69_32 : tailPlate 69 32 = (1254, 57343) := by decide +kernel
theorem groupStats_194_69_32 : statsWU 194 69 32 = (201267, 22862510, 8939062, 3050198668) :=
  statsWU_of_cached (by decide) baseStats_69_32 plateStats_69_32 (by decide +kernel)
theorem groupStats_245_69_32 : statsWU 245 69 32 = (265221, 36932390, 11863555, 6159428968) :=
  statsWU_of_cached (by decide) baseStats_69_32 plateStats_69_32 (by decide +kernel)
theorem groupStats_246_69_32 : statsWU 246 69 32 = (266475, 37240874, 11920898, 6235316032) :=
  statsWU_of_cached (by decide) baseStats_69_32 plateStats_69_32 (by decide +kernel)
theorem groupStats_248_69_32 : statsWU 248 69 32 = (268983, 37861604, 12035584, 6388947334) :=
  statsWU_of_cached (by decide) baseStats_69_32 plateStats_69_32 (by decide +kernel)
theorem groupStats_249_69_32 : statsWU 249 69 32 = (270237, 38173850, 12092927, 6466696588) :=
  statsWU_of_cached (by decide) baseStats_69_32 plateStats_69_32 (by decide +kernel)
theorem groupStats_250_69_32 : statsWU 250 69 32 = (271491, 38487350, 12150270, 6545071588) :=
  statsWU_of_cached (by decide) baseStats_69_32 plateStats_69_32 (by decide +kernel)

def baseRank_69_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData389
def tailRank_69_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData100
theorem rank_eq_69_33 : buildWUTables 69 33 = (baseRank_69_33, tailRank_69_33) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_69_33
private theorem baseStats_69_33 : tailBase 69 33 = (43401, 2092054, 1723154, 109303846) := by decide +kernel
private theorem plateStats_69_33 : tailPlate 69 33 = (1258, 57613) := by decide +kernel
theorem groupStats_247_69_33 : statsWU 247 69 33 = (268583, 37670810, 12035881, 6331983234) :=
  statsWU_of_cached (by decide) baseStats_69_33 plateStats_69_33 (by decide +kernel)

def baseRank_69_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData390
def tailRank_69_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData107
theorem rank_eq_69_34 : buildWUTables 69 34 = (baseRank_69_34, tailRank_69_34) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_69_34
private theorem baseStats_69_34 : tailBase 69 34 = (43470, 2095590, 1727880, 109491900) := by decide +kernel
private theorem plateStats_69_34 : tailPlate 69 34 = (1260, 57750) := by decide +kernel
theorem groupStats_250_69_34 : statsWU 250 69 34 = (272790, 38672130, 12238380, 6576430560) :=
  statsWU_of_cached (by decide) baseStats_69_34 plateStats_69_34 (by decide +kernel)
theorem groupStats_251_69_34 : statsWU 251 69 34 = (274050, 38988390, 12296130, 6655811820) :=
  statsWU_of_cached (by decide) baseStats_69_34 plateStats_69_34 (by decide +kernel)
theorem groupStats_252_69_34 : statsWU 252 69 34 = (275310, 39305910, 12353880, 6735826860) :=
  statsWU_of_cached (by decide) baseStats_69_34 plateStats_69_34 (by decide +kernel)
theorem groupStats_255_69_34 : statsWU 255 69 34 = (279090, 40266030, 12527130, 6979699860) :=
  statsWU_of_cached (by decide) baseStats_69_34 plateStats_69_34 (by decide +kernel)
theorem groupStats_262_69_34 : statsWU 262 69 34 = (287910, 42550410, 12931380, 7571389560) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_69_34
theorem groupStats_263_69_34 : statsWU 263 69 34 = (289170, 42881790, 12989130, 7658542500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_69_34
theorem groupStats_264_69_34 : statsWU 264 69 34 = (290430, 43214430, 13046880, 7746359460) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_69_34
theorem groupStats_266_69_34 : statsWU 266 69 34 = (292950, 43883490, 13162380, 7923995520) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_69_34

def baseRank_69_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData390
def tailRank_69_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData107
theorem rank_eq_69_35 : buildWUTables 69 35 = (baseRank_69_35, tailRank_69_35) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_69_35
private theorem baseStats_69_35 : tailBase 69 35 = (43470, 2095590, 1727880, 109491900) := by decide +kernel
private theorem plateStats_69_35 : tailPlate 69 35 = (1260, 57750) := by decide +kernel
theorem groupStats_248_69_35 : statsWU 248 69 35 = (270270, 38043390, 12122880, 6419559300) :=
  statsWU_of_cached (by decide) baseStats_69_35 plateStats_69_35 (by decide +kernel)
theorem groupStats_249_69_35 : statsWU 249 69 35 = (271530, 38357130, 12180630, 6497680560) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_249_69_35
theorem groupStats_250_69_35 : statsWU 250 69 35 = (272790, 38672130, 12238380, 6576430560) :=
  statsWU_of_cached (by decide) baseStats_69_35 plateStats_69_35 (by decide +kernel)
theorem groupStats_251_69_35 : statsWU 251 69 35 = (274050, 38988390, 12296130, 6655811820) :=
  statsWU_of_cached (by decide) baseStats_69_35 plateStats_69_35 (by decide +kernel)
theorem groupStats_252_69_35 : statsWU 252 69 35 = (275310, 39305910, 12353880, 6735826860) :=
  statsWU_of_cached (by decide) baseStats_69_35 plateStats_69_35 (by decide +kernel)
theorem groupStats_253_69_35 : statsWU 253 69 35 = (276570, 39624690, 12411630, 6816478200) :=
  statsWU_of_cached (by decide) baseStats_69_35 plateStats_69_35 (by decide +kernel)
theorem groupStats_254_69_35 : statsWU 254 69 35 = (277830, 39944730, 12469380, 6897768360) :=
  statsWU_of_cached (by decide) baseStats_69_35 plateStats_69_35 (by decide +kernel)
theorem groupStats_255_69_35 : statsWU 255 69 35 = (279090, 40266030, 12527130, 6979699860) :=
  statsWU_of_cached (by decide) baseStats_69_35 plateStats_69_35 (by decide +kernel)
theorem groupStats_262_69_35 : statsWU 262 69 35 = (287910, 42550410, 12931380, 7571389560) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_69_35
theorem groupStats_263_69_35 : statsWU 263 69 35 = (289170, 42881790, 12989130, 7658542500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_69_35
theorem groupStats_264_69_35 : statsWU 264 69 35 = (290430, 43214430, 13046880, 7746359460) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_69_35
theorem groupStats_266_69_35 : statsWU 266 69 35 = (292950, 43883490, 13162380, 7923995520) :=
  statsWU_of_cached (by decide) baseStats_69_35 plateStats_69_35 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q2 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_69_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData390
def tailRank_69_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData107
theorem rank_eq_69_36 : buildWUTables 69 36 = (baseRank_69_36, tailRank_69_36) := by decide +kernel
private theorem baseStats_69_36 : tailBase 69 36 = (43470, 2095590, 1727880, 109491900) := by decide +kernel
private theorem plateStats_69_36 : tailPlate 69 36 = (1260, 57750) := by decide +kernel
theorem groupStats_249_69_36 : statsWU 249 69 36 = (271530, 38357130, 12180630, 6497680560) :=
  statsWU_of_cached (by decide) baseStats_69_36 plateStats_69_36 (by decide +kernel)
theorem groupStats_252_69_36 : statsWU 252 69 36 = (275310, 39305910, 12353880, 6735826860) :=
  statsWU_of_cached (by decide) baseStats_69_36 plateStats_69_36 (by decide +kernel)
theorem groupStats_253_69_36 : statsWU 253 69 36 = (276570, 39624690, 12411630, 6816478200) :=
  statsWU_of_cached (by decide) baseStats_69_36 plateStats_69_36 (by decide +kernel)
theorem groupStats_254_69_36 : statsWU 254 69 36 = (277830, 39944730, 12469380, 6897768360) :=
  statsWU_of_cached (by decide) baseStats_69_36 plateStats_69_36 (by decide +kernel)
theorem groupStats_255_69_36 : statsWU 255 69 36 = (279090, 40266030, 12527130, 6979699860) :=
  statsWU_of_cached (by decide) baseStats_69_36 plateStats_69_36 (by decide +kernel)
theorem groupStats_257_69_36 : statsWU 257 69 36 = (281610, 40912410, 12642630, 7145496960) :=
  statsWU_of_cached (by decide) baseStats_69_36 plateStats_69_36 (by decide +kernel)

def baseRank_69_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData390
def tailRank_69_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData107
theorem rank_eq_69_37 : buildWUTables 69 37 = (baseRank_69_37, tailRank_69_37) := by decide +kernel
private theorem baseStats_69_37 : tailBase 69 37 = (43470, 2095590, 1727880, 109491900) := by decide +kernel
private theorem plateStats_69_37 : tailPlate 69 37 = (1260, 57750) := by decide +kernel
theorem groupStats_252_69_37 : statsWU 252 69 37 = (275310, 39305910, 12353880, 6735826860) :=
  statsWU_of_cached (by decide) baseStats_69_37 plateStats_69_37 (by decide +kernel)
theorem groupStats_253_69_37 : statsWU 253 69 37 = (276570, 39624690, 12411630, 6816478200) :=
  statsWU_of_cached (by decide) baseStats_69_37 plateStats_69_37 (by decide +kernel)
theorem groupStats_254_69_37 : statsWU 254 69 37 = (277830, 39944730, 12469380, 6897768360) :=
  statsWU_of_cached (by decide) baseStats_69_37 plateStats_69_37 (by decide +kernel)
theorem groupStats_255_69_37 : statsWU 255 69 37 = (279090, 40266030, 12527130, 6979699860) :=
  statsWU_of_cached (by decide) baseStats_69_37 plateStats_69_37 (by decide +kernel)
theorem groupStats_257_69_37 : statsWU 257 69 37 = (281610, 40912410, 12642630, 7145496960) :=
  statsWU_of_cached (by decide) baseStats_69_37 plateStats_69_37 (by decide +kernel)

def baseRank_70_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData391
def tailRank_70_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData86
theorem rank_eq_70_31 : buildWUTables 70 31 = (baseRank_70_31, tailRank_70_31) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_70_31
private theorem baseStats_70_31 : tailBase 70 31 = (44800, 2189760, 1791760, 116059840) := by decide +kernel
private theorem plateStats_70_31 : tailPlate 70 31 = (1280, 59184) := by decide +kernel
theorem groupStats_226_70_31 : statsWU 226 70 31 = (245760, 31931840, 11083648, 4930659520) :=
  statsWU_of_cached (by decide) baseStats_70_31 plateStats_70_31 (by decide +kernel)

def baseRank_70_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData392
def tailRank_70_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData94
theorem rank_eq_70_32 : buildWUTables 70 32 = (baseRank_70_32, tailRank_70_32) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_70_32
private theorem baseStats_70_32 : tailBase 70 32 = (45045, 2202486, 1808147, 116746344) := by decide +kernel
private theorem plateStats_70_32 : tailPlate 70 32 = (1287, 59653) := by decide +kernel
theorem groupStats_248_70_32 : statsWU 248 70 32 = (275418, 38831793, 12486034, 6555902067) :=
  statsWU_of_cached (by decide) baseStats_70_32 plateStats_70_32 (by decide +kernel)
theorem groupStats_249_70_32 : statsWU 249 70 32 = (276705, 39152256, 12545687, 6635697354) :=
  statsWU_of_cached (by decide) baseStats_70_32 plateStats_70_32 (by decide +kernel)
theorem groupStats_250_70_32 : statsWU 250 70 32 = (277992, 39474006, 12605340, 6716134854) :=
  statsWU_of_cached (by decide) baseStats_70_32 plateStats_70_32 (by decide +kernel)
theorem groupStats_258_70_32 : statsWU 258 70 32 = (288288, 42094338, 13082564, 7383063402) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_70_32
theorem groupStats_259_70_32 : statsWU 259 70 32 = (289575, 42427671, 13142217, 7469396649) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_70_32

def baseRank_70_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData393
def tailRank_70_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData101
theorem rank_eq_70_33 : buildWUTables 70 33 = (baseRank_70_33, tailRank_70_33) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_70_33
theorem groupStats_257_70_33 : statsWU 257 70 33 = (288116, 41925077, 13098721, 7325783089) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_70_33
theorem groupStats_258_70_33 : statsWU 258 70 33 = (289408, 42258413, 13158714, 7411783777) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_70_33


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q3 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_70_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData394
def tailRank_70_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData108
theorem rank_eq_70_34 : buildWUTables 70 34 = (baseRank_70_34, tailRank_70_34) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_70_34
private theorem baseStats_70_34 : tailBase 70 34 = (45325, 2217040, 1827280, 117531610) := by decide +kernel
private theorem plateStats_70_34 : tailPlate 70 34 = (1295, 60200) := by decide +kernel
theorem groupStats_255_70_34 : statsWU 255 70 34 = (286195, 41358415, 13024480, 7172413185) :=
  statsWU_of_cached (by decide) baseStats_70_34 plateStats_70_34 (by decide +kernel)
theorem groupStats_256_70_34 : statsWU 256 70 34 = (287490, 41689935, 13084680, 7257282305) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_70_34
theorem groupStats_257_70_34 : statsWU 257 70 34 = (288785, 42022750, 13144880, 7342815760) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_70_34
theorem groupStats_258_70_34 : statsWU 258 70 34 = (290080, 42356860, 13205080, 7429016140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_70_34
theorem groupStats_259_70_34 : statsWU 259 70 34 = (291375, 42692265, 13265280, 7515886035) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_70_34

def baseRank_70_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData395
def tailRank_70_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData115
theorem rank_eq_70_35 : buildWUTables 70 35 = (baseRank_70_35, tailRank_70_35) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_70_35
private theorem baseStats_70_35 : tailBase 70 35 = (45360, 2218860, 1829730, 117629820) := by decide +kernel
private theorem plateStats_70_35 : tailPlate 70 35 = (1296, 60270) := by decide +kernel
theorem groupStats_254_70_35 : statsWU 254 70 35 = (285120, 41059980, 12979680, 7093686780) :=
  statsWU_of_cached (by decide) baseStats_70_35 plateStats_70_35 (by decide +kernel)
theorem groupStats_255_70_35 : statsWU 255 70 35 = (286416, 41390460, 13039950, 7177959180) :=
  statsWU_of_cached (by decide) baseStats_70_35 plateStats_70_35 (by decide +kernel)
theorem groupStats_256_70_35 : statsWU 256 70 35 = (287712, 41722236, 13100220, 7262893836) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_70_35
theorem groupStats_257_70_35 : statsWU 257 70 35 = (289008, 42055308, 13160490, 7348493340) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_70_35
theorem groupStats_258_70_35 : statsWU 258 70 35 = (290304, 42389676, 13220760, 7434760284) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_70_35
theorem groupStats_259_70_35 : statsWU 259 70 35 = (291600, 42725340, 13281030, 7521697260) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_70_35
theorem groupStats_261_70_35 : statsWU 261 70 35 = (294192, 43400556, 13401570, 7697591676) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_70_35
theorem groupStats_266_70_35 : statsWU 266 70 35 = (300672, 45111276, 13702920, 8149234716) :=
  statsWU_of_cached (by decide) baseStats_70_35 plateStats_70_35 (by decide +kernel)
theorem groupStats_267_70_35 : statsWU 267 70 35 = (301968, 45457308, 13763190, 8241625260) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_70_35

def baseRank_70_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData395
def tailRank_70_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData115
theorem rank_eq_70_36 : buildWUTables 70 36 = (baseRank_70_36, tailRank_70_36) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_70_36
private theorem baseStats_70_36 : tailBase 70 36 = (45360, 2218860, 1829730, 117629820) := by decide +kernel
private theorem plateStats_70_36 : tailPlate 70 36 = (1296, 60270) := by decide +kernel
theorem groupStats_258_70_36 : statsWU 258 70 36 = (290304, 42389676, 13220760, 7434760284) :=
  statsWU_of_cached (by decide) baseStats_70_36 plateStats_70_36 (by decide +kernel)
theorem groupStats_259_70_36 : statsWU 259 70 36 = (291600, 42725340, 13281030, 7521697260) :=
  statsWU_of_cached (by decide) baseStats_70_36 plateStats_70_36 (by decide +kernel)

def baseRank_70_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData395
def tailRank_70_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData115
theorem rank_eq_70_37 : buildWUTables 70 37 = (baseRank_70_37, tailRank_70_37) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_70_37
private theorem baseStats_70_37 : tailBase 70 37 = (45360, 2218860, 1829730, 117629820) := by decide +kernel
private theorem plateStats_70_37 : tailPlate 70 37 = (1296, 60270) := by decide +kernel
theorem groupStats_257_70_37 : statsWU 257 70 37 = (289008, 42055308, 13160490, 7348493340) :=
  statsWU_of_cached (by decide) baseStats_70_37 plateStats_70_37 (by decide +kernel)
theorem groupStats_258_70_37 : statsWU 258 70 37 = (290304, 42389676, 13220760, 7434760284) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_70_37
theorem groupStats_259_70_37 : statsWU 259 70 37 = (291600, 42725340, 13281030, 7521697260) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_70_37

def baseRank_71_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData396
def tailRank_71_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData87
theorem rank_eq_71_31 : buildWUTables 71 31 = (baseRank_71_31, tailRank_71_31) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_71_31
theorem groupStats_210_71_31 : statsWU 210 71 31 = (230256, 28116160, 10490000, 4050029200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_210_71_31


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece3

section BundlePiece4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q4 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_71_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData397
def tailRank_71_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData95
theorem rank_eq_71_32 : buildWUTables 71 32 = (baseRank_71_32, tailRank_71_32) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_71_32
private theorem baseStats_71_32 : tailBase 71 32 = (46860, 2324080, 1905288, 124963300) := by decide +kernel
private theorem plateStats_71_32 : tailPlate 71 32 = (1320, 61996) := by decide +kernel
theorem groupStats_186_71_32 : statsWU 186 71 32 = (199980, 22000000, 9096824, 2825004820) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_186_71_32
theorem groupStats_191_71_32 : statsWU 191 71 32 = (206580, 23247400, 9406804, 3060776620) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_191_71_32
theorem groupStats_195_71_32 : statsWU 195 71 32 = (211860, 24269080, 9654788, 3258478300) :=
  statsWU_of_cached (by decide) baseStats_71_32 plateStats_71_32 (by decide +kernel)
theorem groupStats_196_71_32 : statsWU 196 71 32 = (213180, 24527800, 9716784, 3309187420) :=
  statsWU_of_cached (by decide) baseStats_71_32 plateStats_71_32 (by decide +kernel)
theorem groupStats_198_71_32 : statsWU 198 71 32 = (215820, 25049200, 9840776, 3412164580) :=
  statsWU_of_cached (by decide) baseStats_71_32 plateStats_71_32 (by decide +kernel)
theorem groupStats_199_71_32 : statsWU 199 71 32 = (217140, 25311880, 9902772, 3464437900) :=
  statsWU_of_cached (by decide) baseStats_71_32 plateStats_71_32 (by decide +kernel)
theorem groupStats_200_71_32 : statsWU 200 71 32 = (218460, 25575880, 9964768, 3517237900) :=
  statsWU_of_cached (by decide) baseStats_71_32 plateStats_71_32 (by decide +kernel)
theorem groupStats_201_71_32 : statsWU 201 71 32 = (219780, 25841200, 10026764, 3570567220) :=
  statsWU_of_cached (by decide) baseStats_71_32 plateStats_71_32 (by decide +kernel)
theorem groupStats_202_71_32 : statsWU 202 71 32 = (221100, 26107840, 10088760, 3624428500) :=
  statsWU_of_cached (by decide) baseStats_71_32 plateStats_71_32 (by decide +kernel)
theorem groupStats_254_71_32 : statsWU 254 71 32 = (289740, 41792080, 13312552, 7223738500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_254_71_32
theorem groupStats_255_71_32 : statsWU 255 71 32 = (291060, 42128680, 13374548, 7309571500) :=
  statsWU_of_cached (by decide) baseStats_71_32 plateStats_71_32 (by decide +kernel)
theorem groupStats_256_71_32 : statsWU 256 71 32 = (292380, 42466600, 13436544, 7396079020) :=
  statsWU_of_cached (by decide) baseStats_71_32 plateStats_71_32 (by decide +kernel)
theorem groupStats_257_71_32 : statsWU 257 71 32 = (293700, 42805840, 13498540, 7483263700) :=
  statsWU_of_cached (by decide) baseStats_71_32 plateStats_71_32 (by decide +kernel)
theorem groupStats_258_71_32 : statsWU 258 71 32 = (295020, 43146400, 13560536, 7571128180) :=
  statsWU_of_cached (by decide) baseStats_71_32 plateStats_71_32 (by decide +kernel)
theorem groupStats_259_71_32 : statsWU 259 71 32 = (296340, 43488280, 13622532, 7659675100) :=
  statsWU_of_cached (by decide) baseStats_71_32 plateStats_71_32 (by decide +kernel)
theorem groupStats_270_71_32 : statsWU 270 71 32 = (310860, 47336080, 14304488, 8679487300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_71_32

def baseRank_71_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData398
def tailRank_71_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData102
theorem rank_eq_71_33 : buildWUTables 71 33 = (baseRank_71_33, tailRank_71_33) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_71_33
private theorem baseStats_71_33 : tailBase 71 33 = (47073, 2335307, 1919861, 125577725) := by decide +kernel
private theorem plateStats_71_33 : tailPlate 71 33 = (1326, 62407) := by decide +kernel
theorem groupStats_185_71_33 : statsWU 185 71 33 = (199563, 21854027, 9096666, 2792017865) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_185_71_33
theorem groupStats_194_71_33 : statsWU 194 71 33 = (211497, 24121487, 9658329, 3222914825) :=
  statsWU_of_cached (by decide) baseStats_71_33 plateStats_71_33 (by decide +kernel)
theorem groupStats_195_71_33 : statsWU 195 71 33 = (212823, 24380057, 9720736, 3273335975) :=
  statsWU_of_cached (by decide) baseStats_71_33 plateStats_71_33 (by decide +kernel)
theorem groupStats_198_71_33 : statsWU 198 71 33 = (216801, 25163723, 9907957, 3427720829) :=
  statsWU_of_cached (by decide) baseStats_71_33 plateStats_71_33 (by decide +kernel)
theorem groupStats_199_71_33 : statsWU 199 71 33 = (218127, 25427597, 9970364, 3480231755) :=
  statsWU_of_cached (by decide) baseStats_71_33 plateStats_71_33 (by decide +kernel)
theorem groupStats_200_71_33 : statsWU 200 71 33 = (219453, 25692797, 10032771, 3533271755) :=
  statsWU_of_cached (by decide) baseStats_71_33 plateStats_71_33 (by decide +kernel)
theorem groupStats_201_71_33 : statsWU 201 71 33 = (220779, 25959323, 10095178, 3586843481) :=
  statsWU_of_cached (by decide) baseStats_71_33 plateStats_71_33 (by decide +kernel)
theorem groupStats_253_71_33 : statsWU 253 71 33 = (289731, 41645903, 13340342, 7171071869) :=
  statsWU_of_cached (by decide) baseStats_71_33 plateStats_71_33 (by decide +kernel)
theorem groupStats_254_71_33 : statsWU 254 71 33 = (291057, 41982707, 13402749, 7256620085) :=
  statsWU_of_cached (by decide) baseStats_71_33 plateStats_71_33 (by decide +kernel)
theorem groupStats_255_71_33 : statsWU 255 71 33 = (292383, 42320837, 13465156, 7342843235) :=
  statsWU_of_cached (by decide) baseStats_71_33 plateStats_71_33 (by decide +kernel)
theorem groupStats_256_71_33 : statsWU 256 71 33 = (293709, 42660293, 13527563, 7429743971) :=
  statsWU_of_cached (by decide) baseStats_71_33 plateStats_71_33 (by decide +kernel)
theorem groupStats_257_71_33 : statsWU 257 71 33 = (295035, 43001075, 13589970, 7517324945) :=
  statsWU_of_cached (by decide) baseStats_71_33 plateStats_71_33 (by decide +kernel)
theorem groupStats_260_71_33 : statsWU 260 71 33 = (299013, 44031377, 13777191, 7784175815) :=
  statsWU_of_cached (by decide) baseStats_71_33 plateStats_71_33 (by decide +kernel)
theorem groupStats_261_71_33 : statsWU 261 71 33 = (300339, 44377463, 13839598, 7874504261) :=
  statsWU_of_cached (by decide) baseStats_71_33 plateStats_71_33 (by decide +kernel)
theorem groupStats_262_71_33 : statsWU 262 71 33 = (301665, 44724875, 13902005, 7965526205) :=
  statsWU_of_cached (by decide) baseStats_71_33 plateStats_71_33 (by decide +kernel)

def baseRank_71_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData399
def tailRank_71_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData109
theorem rank_eq_71_34 : buildWUTables 71 34 = (baseRank_71_34, tailRank_71_34) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_71_34
private theorem baseStats_71_34 : tailBase 71 34 = (47215, 2342795, 1929725, 125987575) := by decide +kernel
private theorem plateStats_71_34 : tailPlate 71 34 = (1330, 62685) := by decide +kernel
theorem groupStats_185_71_34 : statsWU 185 71 34 = (200165, 21920395, 9138500, 2800471275) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_185_71_34
theorem groupStats_193_71_34 : statsWU 193 71 34 = (210805, 23936675, 9639980, 3182612195) :=
  statsWU_of_cached (by decide) baseStats_71_34 plateStats_71_34 (by decide +kernel)
theorem groupStats_194_71_34 : statsWU 194 71 34 = (212135, 24194695, 9702665, 3232668075) :=
  statsWU_of_cached (by decide) baseStats_71_34 plateStats_71_34 (by decide +kernel)
theorem groupStats_195_71_34 : statsWU 195 71 34 = (213465, 24454045, 9765350, 3283241325) :=
  statsWU_of_cached (by decide) baseStats_71_34 plateStats_71_34 (by decide +kernel)
theorem groupStats_198_71_34 : statsWU 198 71 34 = (217455, 25240075, 9953405, 3438091895) :=
  statsWU_of_cached (by decide) baseStats_71_34 plateStats_71_34 (by decide +kernel)
theorem groupStats_199_71_34 : statsWU 199 71 34 = (218785, 25504745, 10016090, 3490761225) :=
  statsWU_of_cached (by decide) baseStats_71_34 plateStats_71_34 (by decide +kernel)
theorem groupStats_200_71_34 : statsWU 200 71 34 = (220115, 25770745, 10078775, 3543961225) :=
  statsWU_of_cached (by decide) baseStats_71_34 plateStats_71_34 (by decide +kernel)
theorem groupStats_201_71_34 : statsWU 201 71 34 = (221445, 26038075, 10141460, 3597694555) :=
  statsWU_of_cached (by decide) baseStats_71_34 plateStats_71_34 (by decide +kernel)
theorem groupStats_253_71_34 : statsWU 253 71 34 = (290605, 41771975, 13401080, 7192735095) :=
  statsWU_of_cached (by decide) baseStats_71_34 plateStats_71_34 (by decide +kernel)
theorem groupStats_254_71_34 : statsWU 254 71 34 = (291935, 42109795, 13463765, 7278541375) :=
  statsWU_of_cached (by decide) baseStats_71_34 plateStats_71_34 (by decide +kernel)
theorem groupStats_255_71_34 : statsWU 255 71 34 = (293265, 42448945, 13526450, 7365024625) :=
  statsWU_of_cached (by decide) baseStats_71_34 plateStats_71_34 (by decide +kernel)
theorem groupStats_256_71_34 : statsWU 256 71 34 = (294595, 42789425, 13589135, 7452187505) :=
  statsWU_of_cached (by decide) baseStats_71_34 plateStats_71_34 (by decide +kernel)
theorem groupStats_260_71_34 : statsWU 260 71 34 = (299915, 44164645, 13839875, 7807688525) :=
  statsWU_of_cached (by decide) baseStats_71_34 plateStats_71_34 (by decide +kernel)
theorem groupStats_261_71_34 : statsWU 261 71 34 = (301245, 44511775, 13902560, 7898289455) :=
  statsWU_of_cached (by decide) baseStats_71_34 plateStats_71_34 (by decide +kernel)

def baseRank_71_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData400
def tailRank_71_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData116
theorem rank_eq_71_35 : buildWUTables 71 35 = (baseRank_71_35, tailRank_71_35) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_71_35
private theorem baseStats_71_35 : tailBase 71 35 = (47286, 2346540, 1934730, 126192570) := by decide +kernel
private theorem plateStats_71_35 : tailPlate 71 35 = (1332, 62826) := by decide +kernel
theorem groupStats_185_71_35 : statsWU 185 71 35 = (200466, 21953580, 9159720, 2804698050) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_185_71_35
theorem groupStats_190_71_35 : statsWU 190 71 35 = (207126, 23205660, 9473850, 3040102410) :=
  statsWU_of_cached (by decide) baseStats_71_35 plateStats_71_35 (by decide +kernel)
theorem groupStats_193_71_35 : statsWU 193 71 35 = (211122, 23972892, 9662328, 3187413618) :=
  statsWU_of_cached (by decide) baseStats_71_35 plateStats_71_35 (by decide +kernel)
theorem groupStats_194_71_35 : statsWU 194 71 35 = (212454, 24231300, 9725154, 3237544770) :=
  statsWU_of_cached (by decide) baseStats_71_35 plateStats_71_35 (by decide +kernel)
theorem groupStats_195_71_35 : statsWU 195 71 35 = (213786, 24491040, 9787980, 3288194070) :=
  statsWU_of_cached (by decide) baseStats_71_35 plateStats_71_35 (by decide +kernel)
theorem groupStats_198_71_35 : statsWU 198 71 35 = (217782, 25278252, 9976458, 3443277498) :=
  statsWU_of_cached (by decide) baseStats_71_35 plateStats_71_35 (by decide +kernel)
theorem groupStats_199_71_35 : statsWU 199 71 35 = (219114, 25543320, 10039284, 3496026030) :=
  statsWU_of_cached (by decide) baseStats_71_35 plateStats_71_35 (by decide +kernel)
theorem groupStats_200_71_35 : statsWU 200 71 35 = (220446, 25809720, 10102110, 3549306030) :=
  statsWU_of_cached (by decide) baseStats_71_35 plateStats_71_35 (by decide +kernel)
theorem groupStats_201_71_35 : statsWU 201 71 35 = (221778, 26077452, 10164936, 3603120162) :=
  statsWU_of_cached (by decide) baseStats_71_35 plateStats_71_35 (by decide +kernel)
theorem groupStats_253_71_35 : statsWU 253 71 35 = (291042, 41835012, 13431888, 7203566778) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_71_35
theorem groupStats_254_71_35 : statsWU 254 71 35 = (292374, 42173340, 13494714, 7289502090) :=
  statsWU_of_cached (by decide) baseStats_71_35 plateStats_71_35 (by decide +kernel)
theorem groupStats_255_71_35 : statsWU 255 71 35 = (293706, 42513000, 13557540, 7376115390) :=
  statsWU_of_cached (by decide) baseStats_71_35 plateStats_71_35 (by decide +kernel)
theorem groupStats_256_71_35 : statsWU 256 71 35 = (295038, 42853992, 13620366, 7463409342) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_71_35
theorem groupStats_257_71_35 : statsWU 257 71 35 = (296370, 43196316, 13683192, 7551386610) :=
  statsWU_of_cached (by decide) baseStats_71_35 plateStats_71_35 (by decide +kernel)
theorem groupStats_259_71_35 : statsWU 259 71 35 = (299034, 43884960, 13808844, 7729401750) :=
  statsWU_of_cached (by decide) baseStats_71_35 plateStats_71_35 (by decide +kernel)
theorem groupStats_260_71_35 : statsWU 260 71 35 = (300366, 44231280, 13871670, 7819444950) :=
  statsWU_of_cached (by decide) baseStats_71_35 plateStats_71_35 (by decide +kernel)
theorem groupStats_261_71_35 : statsWU 261 71 35 = (301698, 44578932, 13934496, 7910182122) :=
  statsWU_of_cached (by decide) baseStats_71_35 plateStats_71_35 (by decide +kernel)
theorem groupStats_262_71_35 : statsWU 262 71 35 = (303030, 44927916, 13997322, 8001615930) :=
  statsWU_of_cached (by decide) baseStats_71_35 plateStats_71_35 (by decide +kernel)

def baseRank_71_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData400
def tailRank_71_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData116
theorem rank_eq_71_36 : buildWUTables 71 36 = (baseRank_71_36, tailRank_71_36) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_71_36
private theorem baseStats_71_36 : tailBase 71 36 = (47286, 2346540, 1934730, 126192570) := by decide +kernel
private theorem plateStats_71_36 : tailPlate 71 36 = (1332, 62826) := by decide +kernel
theorem groupStats_253_71_36 : statsWU 253 71 36 = (291042, 41835012, 13431888, 7203566778) :=
  statsWU_of_cached (by decide) baseStats_71_36 plateStats_71_36 (by decide +kernel)
theorem groupStats_254_71_36 : statsWU 254 71 36 = (292374, 42173340, 13494714, 7289502090) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_254_71_36
theorem groupStats_255_71_36 : statsWU 255 71 36 = (293706, 42513000, 13557540, 7376115390) :=
  statsWU_of_cached (by decide) baseStats_71_36 plateStats_71_36 (by decide +kernel)
theorem groupStats_256_71_36 : statsWU 256 71 36 = (295038, 42853992, 13620366, 7463409342) :=
  statsWU_of_cached (by decide) baseStats_71_36 plateStats_71_36 (by decide +kernel)
theorem groupStats_257_71_36 : statsWU 257 71 36 = (296370, 43196316, 13683192, 7551386610) :=
  statsWU_of_cached (by decide) baseStats_71_36 plateStats_71_36 (by decide +kernel)
theorem groupStats_258_71_36 : statsWU 258 71 36 = (297702, 43539972, 13746018, 7640049858) :=
  statsWU_of_cached (by decide) baseStats_71_36 plateStats_71_36 (by decide +kernel)
theorem groupStats_261_71_36 : statsWU 261 71 36 = (301698, 44578932, 13934496, 7910182122) :=
  statsWU_of_cached (by decide) baseStats_71_36 plateStats_71_36 (by decide +kernel)
theorem groupStats_262_71_36 : statsWU 262 71 36 = (303030, 44927916, 13997322, 8001615930) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_71_36


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece4

section BundlePiece5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q5 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_71_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData400
def tailRank_71_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData116
theorem rank_eq_71_37 : buildWUTables 71 37 = (baseRank_71_37, tailRank_71_37) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_71_37
private theorem baseStats_71_37 : tailBase 71 37 = (47286, 2346540, 1934730, 126192570) := by decide +kernel
private theorem plateStats_71_37 : tailPlate 71 37 = (1332, 62826) := by decide +kernel
theorem groupStats_253_71_37 : statsWU 253 71 37 = (291042, 41835012, 13431888, 7203566778) :=
  statsWU_of_cached (by decide) baseStats_71_37 plateStats_71_37 (by decide +kernel)
theorem groupStats_254_71_37 : statsWU 254 71 37 = (292374, 42173340, 13494714, 7289502090) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_254_71_37
theorem groupStats_255_71_37 : statsWU 255 71 37 = (293706, 42513000, 13557540, 7376115390) :=
  statsWU_of_cached (by decide) baseStats_71_37 plateStats_71_37 (by decide +kernel)
theorem groupStats_257_71_37 : statsWU 257 71 37 = (296370, 43196316, 13683192, 7551386610) :=
  statsWU_of_cached (by decide) baseStats_71_37 plateStats_71_37 (by decide +kernel)
theorem groupStats_261_71_37 : statsWU 261 71 37 = (301698, 44578932, 13934496, 7910182122) :=
  statsWU_of_cached (by decide) baseStats_71_37 plateStats_71_37 (by decide +kernel)
theorem groupStats_262_71_37 : statsWU 262 71 37 = (303030, 44927916, 13997322, 8001615930) :=
  statsWU_of_cached (by decide) baseStats_71_37 plateStats_71_37 (by decide +kernel)

def baseRank_72_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData401
def tailRank_72_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData96
theorem rank_eq_72_32 : buildWUTables 72 32 = (baseRank_72_32, tailRank_72_32) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_72_32
private theorem baseStats_72_32 : tailBase 72 32 = (48708, 2449832, 2005300, 133591612) := by decide +kernel
private theorem plateStats_72_32 : tailPlate 72 32 = (1353, 64372) := by decide +kernel
theorem groupStats_181_72_32 : statsWU 181 72 32 = (197538, 21276827, 9086220, 2665264327) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_181_72_32
theorem groupStats_182_72_32 : statsWU 182 72 32 = (198891, 21523073, 9150592, 2710081099) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_183_72_32 : statsWU 183 72 32 = (200244, 21770672, 9214964, 2755391716) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_184_72_32 : statsWU 184 72 32 = (201597, 22019624, 9279336, 2801198884) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_185_72_32 : statsWU 185 72 32 = (202950, 22269929, 9343708, 2847505309) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_186_72_32 : statsWU 186 72 32 = (204303, 22521587, 9408080, 2894313697) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_187_72_32 : statsWU 187 72 32 = (205656, 22774598, 9472452, 2941626754) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_189_72_32 : statsWU 189 72 32 = (208362, 23284679, 9601196, 3037777699) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_190_72_32 : statsWU 190 72 32 = (209715, 23541749, 9665568, 3086620999) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_191_72_32 : statsWU 191 72 32 = (211068, 23800172, 9729940, 3135979792) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_192_72_32 : statsWU 192 72 32 = (212421, 24059948, 9794312, 3185856784) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_193_72_32 : statsWU 193 72 32 = (213774, 24321077, 9858684, 3236254681) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_194_72_32 : statsWU 194 72 32 = (215127, 24583559, 9923056, 3287176189) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_196_72_32 : statsWU 196 72 32 = (217833, 25112582, 10051800, 3390600862) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_197_72_32 : statsWU 197 72 32 = (219186, 25379123, 10116172, 3443109439) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_198_72_32 : statsWU 198 72 32 = (220539, 25647017, 10180544, 3496152451) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_199_72_32 : statsWU 199 72 32 = (221892, 25916264, 10244916, 3549732604) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_200_72_32 : statsWU 200 72 32 = (223245, 26186864, 10309288, 3603852604) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_242_72_32 : statsWU 242 72 32 = (280071, 38773823, 13012912, 6400212709) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_247_72_32 : statsWU 247 72 32 = (286836, 40431248, 13334772, 6806295364) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_248_72_32 : statsWU 248 72 32 = (288189, 40766792, 13399144, 6889510276) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_249_72_32 : statsWU 249 72 32 = (289542, 41103689, 13463516, 6973397629) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_250_72_32 : statsWU 250 72 32 = (290895, 41441939, 13527888, 7057960129) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_251_72_32 : statsWU 251 72 32 = (292248, 41781542, 13592260, 7143200482) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)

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
theorem groupStats_182_72_33 : statsWU 182 72 33 = (199920, 21635220, 9221565, 2724158540) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_183_72_33 : statsWU 183 72 33 = (201280, 21884100, 9286420, 2769703580) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_184_72_33 : statsWU 184 72 33 = (202640, 22134340, 9351275, 2815747740) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_185_72_33 : statsWU 185 72 33 = (204000, 22385940, 9416130, 2862293740) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_186_72_33 : statsWU 186 72 33 = (205360, 22638900, 9480985, 2909344300) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_187_72_33 : statsWU 187 72 33 = (206720, 22893220, 9545840, 2956902140) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_188_72_33 : statsWU 188 72 33 = (208080, 23148900, 9610695, 3004969980) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_189_72_33 : statsWU 189 72 33 = (209440, 23405940, 9675550, 3053550540) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_190_72_33 : statsWU 190 72 33 = (210800, 23664340, 9740405, 3102646540) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_191_72_33 : statsWU 191 72 33 = (212160, 23924100, 9805260, 3152260700) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_192_72_33 : statsWU 192 72 33 = (213520, 24185220, 9870115, 3202395740) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_193_72_33 : statsWU 193 72 33 = (214880, 24447700, 9934970, 3253054380) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_194_72_33 : statsWU 194 72 33 = (216240, 24711540, 9999825, 3304239340) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_195_72_33 : statsWU 195 72 33 = (217600, 24976740, 10064680, 3355953340) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_196_72_33 : statsWU 196 72 33 = (218960, 25243300, 10129535, 3408199100) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_197_72_33 : statsWU 197 72 33 = (220320, 25511220, 10194390, 3460979340) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_198_72_33 : statsWU 198 72 33 = (221680, 25780500, 10259245, 3514296780) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_199_72_33 : statsWU 199 72 33 = (223040, 26051140, 10324100, 3568154140) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_200_72_33 : statsWU 200 72 33 = (224400, 26323140, 10388955, 3622554140) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_246_72_33 : statsWU 246 72 33 = (286960, 40305300, 13372285, 6758593100) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_247_72_33 : statsWU 247 72 33 = (288320, 40641220, 13437140, 6841565340) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_248_72_33 : statsWU 248 72 33 = (289680, 40978500, 13501995, 6925210780) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_249_72_33 : statsWU 249 72 33 = (291040, 41317140, 13566850, 7009532140) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_250_72_33 : statsWU 250 72 33 = (292400, 41657140, 13631705, 7094532140) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_261_72_33 : statsWU 261 72 33 = (307360, 45486900, 14345110, 8075100300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_72_33
theorem groupStats_262_72_33 : statsWU 262 72 33 = (308720, 45843220, 14409965, 8168456140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_72_33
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
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_179_72_34
theorem groupStats_180_72_34 : statsWU 180 72 34 = (197925, 21219835, 9142595, 2644281185) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_180_72_34
theorem groupStats_181_72_34 : statsWU 181 72 34 = (199290, 21466900, 9207800, 2688999950) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_181_72_34
theorem groupStats_182_72_34 : statsWU 182 72 34 = (200655, 21715330, 9273005, 2734214210) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_183_72_34 : statsWU 183 72 34 = (202020, 21965125, 9338210, 2779926695) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_184_72_34 : statsWU 184 72 34 = (203385, 22216285, 9403415, 2826140135) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_185_72_34 : statsWU 185 72 34 = (204750, 22468810, 9468620, 2872857260) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_186_72_34 : statsWU 186 72 34 = (206115, 22722700, 9533825, 2920080800) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_187_72_34 : statsWU 187 72 34 = (207480, 22977955, 9599030, 2967813485) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_188_72_34 : statsWU 188 72 34 = (208845, 23234575, 9664235, 3016058045) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_189_72_34 : statsWU 189 72 34 = (210210, 23492560, 9729440, 3064817210) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_190_72_34 : statsWU 190 72 34 = (211575, 23751910, 9794645, 3114093710) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_191_72_34 : statsWU 191 72 34 = (212940, 24012625, 9859850, 3163890275) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_192_72_34 : statsWU 192 72 34 = (214305, 24274705, 9925055, 3214209635) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_193_72_34 : statsWU 193 72 34 = (215670, 24538150, 9990260, 3265054520) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_195_72_34 : statsWU 195 72 34 = (218400, 25069135, 10120670, 3368331785) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_196_72_34 : statsWU 196 72 34 = (219765, 25336675, 10185875, 3420769625) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_197_72_34 : statsWU 197 72 34 = (221130, 25605580, 10251080, 3473743910) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_198_72_34 : statsWU 198 72 34 = (222495, 25875850, 10316285, 3527257370) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_199_72_34 : statsWU 199 72 34 = (223860, 26147485, 10381490, 3581312735) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_246_72_34 : statsWU 246 72 34 = (288015, 40454050, 13446125, 6783481250) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_247_72_34 : statsWU 247 72 34 = (289380, 40791205, 13511330, 6866758535) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_248_72_34 : statsWU 248 72 34 = (290745, 41129725, 13576535, 6950711495) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_249_72_34 : statsWU 249 72 34 = (292110, 41469610, 13641740, 7035342860) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_254_72_34 : statsWU 254 72 34 = (298935, 43189510, 13967765, 7468771310) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_260_72_34 : statsWU 260 72 34 = (307125, 45298435, 14358995, 8011843385) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_72_34
theorem groupStats_261_72_34 : statsWU 261 72 34 = (308490, 45654700, 14424200, 8104828550) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_72_34
theorem groupStats_262_72_34 : statsWU 262 72 34 = (309855, 46012330, 14489405, 8198527610) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_72_34
theorem groupStats_264_72_34 : statsWU 264 72 34 = (312585, 46731685, 14619815, 8388078335) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_72_34
theorem groupStats_265_72_34 : statsWU 265 72 34 = (313950, 47093410, 14685020, 8483935460) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_268_72_34 : statsWU 268 72 34 = (318045, 48186775, 14880635, 8775866645) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_72_34
theorem groupStats_269_72_34 : statsWU 269 72 34 = (319410, 48553960, 14945840, 8874639410) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_72_34
theorem groupStats_280_72_34 : statsWU 280 72 34 = (334425, 52683085, 15663095, 10010298935) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)

def baseRank_72_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData404
def tailRank_72_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData117
theorem rank_eq_72_35 : buildWUTables 72 35 = (baseRank_72_35, tailRank_72_35) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_72_35
private theorem baseStats_72_35 : tailBase 72 35 = (49248, 2478702, 2042916, 135194082) := by decide +kernel
private theorem plateStats_72_35 : tailPlate 72 35 = (1368, 65418) := by decide +kernel
theorem groupStats_178_72_35 : statsWU 178 72 35 = (195624, 20775702, 9042642, 2561961786) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_179_72_35 : statsWU 179 72 35 = (196992, 21020574, 9108060, 2605793874) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_179_72_35
theorem groupStats_180_72_35 : statsWU 180 72 35 = (198360, 21266814, 9173478, 2650117074) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_180_72_35
theorem groupStats_181_72_35 : statsWU 181 72 35 = (199728, 21514422, 9238896, 2694934122) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_182_72_35 : statsWU 182 72 35 = (201096, 21763398, 9304314, 2740247754) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_183_72_35 : statsWU 183 72 35 = (202464, 22013742, 9369732, 2786060706) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_184_72_35 : statsWU 184 72 35 = (203832, 22265454, 9435150, 2832375714) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_185_72_35 : statsWU 185 72 35 = (205200, 22518534, 9500568, 2879195514) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_186_72_35 : statsWU 186 72 35 = (206568, 22772982, 9565986, 2926522842) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_187_72_35 : statsWU 187 72 35 = (207936, 23028798, 9631404, 2974360434) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_188_72_35 : statsWU 188 72 35 = (209304, 23285982, 9696822, 3022711026) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_189_72_35 : statsWU 189 72 35 = (210672, 23544534, 9762240, 3071577354) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_190_72_35 : statsWU 190 72 35 = (212040, 23804454, 9827658, 3120962154) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_191_72_35 : statsWU 191 72 35 = (213408, 24065742, 9893076, 3170868162) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_192_72_35 : statsWU 192 72 35 = (214776, 24328398, 9958494, 3221298114) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_193_72_35 : statsWU 193 72 35 = (216144, 24592422, 10023912, 3272254746) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_194_72_35 : statsWU 194 72 35 = (217512, 24857814, 10089330, 3323740794) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_195_72_35 : statsWU 195 72 35 = (218880, 25124574, 10154748, 3375758994) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_196_72_35 : statsWU 196 72 35 = (220248, 25392702, 10220166, 3428312082) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_197_72_35 : statsWU 197 72 35 = (221616, 25662198, 10285584, 3481402794) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_198_72_35 : statsWU 198 72 35 = (222984, 25933062, 10351002, 3535033866) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_199_72_35 : statsWU 199 72 35 = (224352, 26205294, 10416420, 3589208034) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_245_72_35 : statsWU 245 72 35 = (287280, 40206774, 13425648, 6715628394) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_246_72_35 : statsWU 246 72 35 = (288648, 40543302, 13491066, 6798414282) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_247_72_35 : statsWU 247 72 35 = (290016, 40881198, 13556484, 6881874594) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_248_72_35 : statsWU 248 72 35 = (291384, 41220462, 13621902, 6966012066) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_254_72_35 : statsWU 254 72 35 = (299592, 43284774, 14014410, 7485210474) :=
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
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_263_72_35
theorem groupStats_264_72_35 : statsWU 264 72 35 = (313272, 46834734, 14668590, 8406537954) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_265_72_35 : statsWU 265 72 35 = (314640, 47197254, 14734008, 8502605754) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_267_72_35 : statsWU 267 72 35 = (317376, 47926398, 14864844, 8696923314) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_72_35
theorem groupStats_268_72_35 : statsWU 268 72 35 = (318744, 48293022, 14930262, 8795178546) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_72_35
theorem groupStats_280_72_35 : statsWU 280 72 35 = (335160, 52799214, 15715278, 10032323874) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece5

section BundlePiece6

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q6 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_72_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData405
def tailRank_72_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData124
theorem rank_eq_72_36 : buildWUTables 72 36 = (baseRank_72_36, tailRank_72_36) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_72_36
private theorem baseStats_72_36 : tailBase 72 36 = (49284, 2480628, 2045508, 135301008) := by decide +kernel
private theorem plateStats_72_36 : tailPlate 72 36 = (1369, 65490) := by decide +kernel
theorem groupStats_245_72_36 : statsWU 245 72 36 = (287490, 40236279, 13440768, 6720545579) :=
  statsWU_of_cached (by decide) baseStats_72_36 plateStats_72_36 (by decide +kernel)
theorem groupStats_246_72_36 : statsWU 246 72 36 = (288859, 40573053, 13506258, 6803391983) :=
  statsWU_of_cached (by decide) baseStats_72_36 plateStats_72_36 (by decide +kernel)
theorem groupStats_247_72_36 : statsWU 247 72 36 = (290228, 40911196, 13571748, 6886913304) :=
  statsWU_of_cached (by decide) baseStats_72_36 plateStats_72_36 (by decide +kernel)
theorem groupStats_248_72_36 : statsWU 248 72 36 = (291597, 41250708, 13637238, 6971112280) :=
  statsWU_of_cached (by decide) baseStats_72_36 plateStats_72_36 (by decide +kernel)
theorem groupStats_253_72_36 : statsWU 253 72 36 = (298442, 42968803, 13964688, 7402367815) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_72_36
theorem groupStats_254_72_36 : statsWU 254 72 36 = (299811, 43316529, 14030178, 7490690219) :=
  statsWU_of_cached (by decide) baseStats_72_36 plateStats_72_36 (by decide +kernel)
theorem groupStats_260_72_36 : statsWU 260 72 36 = (308025, 45431634, 14423118, 8035353714) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_72_36
theorem groupStats_261_72_36 : statsWU 261 72 36 = (309394, 45788943, 14488608, 8128611363) :=
  statsWU_of_cached (by decide) baseStats_72_36 plateStats_72_36 (by decide +kernel)
theorem groupStats_262_72_36 : statsWU 262 72 36 = (310763, 46147621, 14554098, 8222584999) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_72_36
theorem groupStats_280_72_36 : statsWU 280 72 36 = (335405, 52837924, 15732918, 10039665544) :=
  statsWU_of_cached (by decide) baseStats_72_36 plateStats_72_36 (by decide +kernel)

def baseRank_72_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData405
def tailRank_72_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData124
theorem rank_eq_72_37 : buildWUTables 72 37 = (baseRank_72_37, tailRank_72_37) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_72_37
private theorem baseStats_72_37 : tailBase 72 37 = (49284, 2480628, 2045508, 135301008) := by decide +kernel
private theorem plateStats_72_37 : tailPlate 72 37 = (1369, 65490) := by decide +kernel
theorem groupStats_245_72_37 : statsWU 245 72 37 = (287490, 40236279, 13440768, 6720545579) :=
  statsWU_of_cached (by decide) baseStats_72_37 plateStats_72_37 (by decide +kernel)
theorem groupStats_246_72_37 : statsWU 246 72 37 = (288859, 40573053, 13506258, 6803391983) :=
  statsWU_of_cached (by decide) baseStats_72_37 plateStats_72_37 (by decide +kernel)
theorem groupStats_247_72_37 : statsWU 247 72 37 = (290228, 40911196, 13571748, 6886913304) :=
  statsWU_of_cached (by decide) baseStats_72_37 plateStats_72_37 (by decide +kernel)
theorem groupStats_248_72_37 : statsWU 248 72 37 = (291597, 41250708, 13637238, 6971112280) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_248_72_37
theorem groupStats_253_72_37 : statsWU 253 72 37 = (298442, 42968803, 13964688, 7402367815) :=
  statsWU_of_cached (by decide) baseStats_72_37 plateStats_72_37 (by decide +kernel)
theorem groupStats_254_72_37 : statsWU 254 72 37 = (299811, 43316529, 14030178, 7490690219) :=
  statsWU_of_cached (by decide) baseStats_72_37 plateStats_72_37 (by decide +kernel)
theorem groupStats_259_72_37 : statsWU 259 72 37 = (306656, 45075694, 14357628, 7942809314) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_72_37
theorem groupStats_260_72_37 : statsWU 260 72 37 = (308025, 45431634, 14423118, 8035353714) :=
  statsWU_of_cached (by decide) baseStats_72_37 plateStats_72_37 (by decide +kernel)
theorem groupStats_261_72_37 : statsWU 261 72 37 = (309394, 45788943, 14488608, 8128611363) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_261_72_37
theorem groupStats_262_72_37 : statsWU 262 72 37 = (310763, 46147621, 14554098, 8222584999) :=
  statsWU_of_cached (by decide) baseStats_72_37 plateStats_72_37 (by decide +kernel)
theorem groupStats_280_72_37 : statsWU 280 72 37 = (335405, 52837924, 15732918, 10039665544) :=
  statsWU_of_cached (by decide) baseStats_72_37 plateStats_72_37 (by decide +kernel)

def baseRank_72_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData405
def tailRank_72_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData124
theorem rank_eq_72_38 : buildWUTables 72 38 = (baseRank_72_38, tailRank_72_38) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_72_38
private theorem baseStats_72_38 : tailBase 72 38 = (49284, 2480628, 2045508, 135301008) := by decide +kernel
private theorem plateStats_72_38 : tailPlate 72 38 = (1369, 65490) := by decide +kernel
theorem groupStats_280_72_38 : statsWU 280 72 38 = (335405, 52837924, 15732918, 10039665544) :=
  statsWU_of_cached (by decide) baseStats_72_38 plateStats_72_38 (by decide +kernel)

def baseRank_72_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData405
def tailRank_72_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData124
theorem rank_eq_72_39 : buildWUTables 72 39 = (baseRank_72_39, tailRank_72_39) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_72_39
private theorem baseStats_72_39 : tailBase 72 39 = (49284, 2480628, 2045508, 135301008) := by decide +kernel
private theorem plateStats_72_39 : tailPlate 72 39 = (1369, 65490) := by decide +kernel
theorem groupStats_280_72_39 : statsWU 280 72 39 = (335405, 52837924, 15732918, 10039665544) :=
  statsWU_of_cached (by decide) baseStats_72_39 plateStats_72_39 (by decide +kernel)

def baseRank_73_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData406
def tailRank_73_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData104
theorem rank_eq_73_33 : buildWUTables 73 33 = (baseRank_73_33, tailRank_73_33) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_73_33
private theorem baseStats_73_33 : tailBase 73 33 = (50881, 2595628, 2128468, 143534604) := by decide +kernel
private theorem plateStats_73_33 : tailPlate 73 33 = (1394, 67337) := by decide +kernel
theorem groupStats_176_73_33 : statsWU 176 73 33 = (195857, 20645140, 9131516, 2521358468) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_177_73_33 : statsWU 177 73 33 = (197251, 20891878, 9198853, 2565031094) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_178_73_33 : statsWU 178 73 33 = (198645, 21140010, 9266190, 2609198590) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_182_73_33 : statsWU 182 73 33 = (204221, 22146478, 9535538, 2790873034) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_183_73_33 : statsWU 183 73 33 = (205615, 22401580, 9602875, 2837556700) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_189_73_33 : statsWU 189 73 33 = (213979, 23961466, 10006897, 3128499834) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_190_73_33 : statsWU 190 73 33 = (215373, 24226326, 10074234, 3178823234) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_192_73_33 : statsWU 192 73 33 = (218161, 24760228, 10208908, 3281066164) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_193_73_33 : statsWU 193 73 33 = (219555, 25029270, 10276245, 3332991270) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_194_73_33 : statsWU 194 73 33 = (220949, 25299706, 10343582, 3385455854) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_195_73_33 : statsWU 195 73 33 = (222343, 25571536, 10410919, 3438462704) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_197_73_33 : statsWU 197 73 33 = (225131, 26119378, 10545593, 3546114354) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_198_73_33 : statsWU 198 73 33 = (226525, 26395390, 10612930, 3600764730) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_203_73_33 : statsWU 203 73 33 = (233495, 27796360, 10949615, 3882373640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_203_73_33
theorem groupStats_204_73_33 : statsWU 204 73 33 = (234889, 28080736, 11016952, 3940386344) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_205_73_33 : statsWU 205 73 33 = (236283, 28366506, 11084289, 3998969194) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_236_73_33 : statsWU 236 73 33 = (279497, 37916800, 13171736, 6113041288) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_236_73_33
theorem groupStats_237_73_33 : statsWU 237 73 33 = (280891, 38247178, 13239073, 6191340874) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_238_73_33 : statsWU 238 73 33 = (282285, 38578950, 13306410, 6270302610) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_238_73_33
theorem groupStats_239_73_33 : statsWU 239 73 33 = (283679, 38912116, 13373747, 6349929284) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_240_73_33 : statsWU 240 73 33 = (285073, 39246676, 13441084, 6430223684) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_241_73_33 : statsWU 241 73 33 = (286467, 39582630, 13508421, 6511188598) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_242_73_33 : statsWU 242 73 33 = (287861, 39919978, 13575758, 6592826814) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_243_73_33 : statsWU 243 73 33 = (289255, 40258720, 13643095, 6675141120) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_244_73_33 : statsWU 244 73 33 = (290649, 40598856, 13710432, 6758134304) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_245_73_33 : statsWU 245 73 33 = (292043, 40940386, 13777769, 6841809154) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_246_73_33 : statsWU 246 73 33 = (293437, 41283310, 13845106, 6926168458) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_247_73_33 : statsWU 247 73 33 = (294831, 41627628, 13912443, 7011215004) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_248_73_33 : statsWU 248 73 33 = (296225, 41973340, 13979780, 7096951580) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_249_73_33 : statsWU 249 73 33 = (297619, 42320446, 14047117, 7183380974) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_250_73_33 : statsWU 250 73 33 = (299013, 42668946, 14114454, 7270505974) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_251_73_33 : statsWU 251 73 33 = (300407, 43018840, 14181791, 7358329368) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_252_73_33 : statsWU 252 73 33 = (301801, 43370128, 14249128, 7446853944) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_264_73_33 : statsWU 264 73 33 = (318529, 47694316, 15057172, 8564855884) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_264_73_33
theorem groupStats_265_73_33 : statsWU 265 73 33 = (319923, 48063726, 15124509, 8662749534) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_73_33
theorem groupStats_266_73_33 : statsWU 266 73 33 = (321317, 48434530, 15191846, 8761383398) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_73_33
theorem groupStats_269_73_33 : statsWU 269 73 33 = (325499, 49555306, 15393857, 9061754154) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_73_33
theorem groupStats_270_73_33 : statsWU 270 73 33 = (326893, 49931686, 15461194, 9163376754) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_73_33
theorem groupStats_271_73_33 : statsWU 271 73 33 = (328287, 50309460, 15528531, 9265753508) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_73_33


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece6

section BundlePiece7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q7 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_73_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData407
def tailRank_73_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData111
theorem rank_eq_73_34 : buildWUTables 73 34 = (baseRank_73_34, tailRank_73_34) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_73_34
private theorem baseStats_73_34 : tailBase 73 34 = (51100, 2607500, 2143890, 144202800) := by decide +kernel
private theorem plateStats_73_34 : tailPlate 73 34 = (1400, 67760) := by decide +kernel
theorem groupStats_176_73_34 : statsWU 176 73 34 = (196700, 20734700, 9190930, 2532261200) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_177_73_34 : statsWU 177 73 34 = (198100, 20982500, 9258690, 2576121800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_182_73_34 : statsWU 182 73 34 = (205100, 22242500, 9597490, 2802935800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_190_73_34 : statsWU 190 73 34 = (216300, 24331300, 10139570, 3192555800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_192_73_34 : statsWU 192 73 34 = (219100, 24867500, 10275090, 3295238800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_193_73_34 : statsWU 193 73 34 = (220500, 25137700, 10342850, 3347387400) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_195_73_34 : statsWU 195 73 34 = (223300, 25682300, 10478370, 3453312800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_196_73_34 : statsWU 196 73 34 = (224700, 25956700, 10546130, 3507095200) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_200_73_34 : statsWU 200 73 34 = (230300, 27068300, 10817170, 3727754800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_202_73_34 : statsWU 202 73 34 = (233100, 27632500, 10952690, 3841441800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_202_73_34
theorem groupStats_203_73_34 : statsWU 203 73 34 = (234500, 27916700, 11020450, 3899134400) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_203_73_34
theorem groupStats_204_73_34 : statsWU 204 73 34 = (235900, 28202300, 11088210, 3957396800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_236_73_34 : statsWU 236 73 34 = (280700, 38080700, 13256530, 6139403200) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_237_73_34 : statsWU 237 73 34 = (282100, 38412500, 13324290, 6218039800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_238_73_34 : statsWU 238 73 34 = (283500, 38745700, 13392050, 6297341400) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_239_73_34 : statsWU 239 73 34 = (284900, 39080300, 13459810, 6377310800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_240_73_34 : statsWU 240 73 34 = (286300, 39416300, 13527570, 6457950800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_241_73_34 : statsWU 241 73 34 = (287700, 39753700, 13595330, 6539264200) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_242_73_34 : statsWU 242 73 34 = (289100, 40092500, 13663090, 6621253800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_243_73_34 : statsWU 243 73 34 = (290500, 40432700, 13730850, 6703922400) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_244_73_34 : statsWU 244 73 34 = (291900, 40774300, 13798610, 6787272800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_245_73_34 : statsWU 245 73 34 = (293300, 41117300, 13866370, 6871307800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_246_73_34 : statsWU 246 73 34 = (294700, 41461700, 13934130, 6956030200) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_247_73_34 : statsWU 247 73 34 = (296100, 41807500, 14001890, 7041442800) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_247_73_34
theorem groupStats_248_73_34 : statsWU 248 73 34 = (297500, 42154700, 14069650, 7127548400) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_249_73_34 : statsWU 249 73 34 = (298900, 42503300, 14137410, 7214349800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_250_73_34 : statsWU 250 73 34 = (300300, 42853300, 14205170, 7301849800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_251_73_34 : statsWU 251 73 34 = (301700, 43204700, 14272930, 7390051200) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_264_73_34 : statsWU 264 73 34 = (319900, 47900300, 15153810, 8601770800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_73_34
theorem groupStats_265_73_34 : statsWU 265 73 34 = (321300, 48271300, 15221570, 8700085800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_73_34
theorem groupStats_267_73_34 : statsWU 267 73 34 = (324100, 49017500, 15357090, 8898948800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_73_34
theorem groupStats_268_73_34 : statsWU 268 73 34 = (325500, 49392700, 15424850, 8999502400) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_73_34
theorem groupStats_269_73_34 : statsWU 269 73 34 = (326900, 49769300, 15492610, 9100807800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_73_34
theorem groupStats_270_73_34 : statsWU 270 73 34 = (328300, 50147300, 15560370, 9202867800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_73_34

def baseRank_73_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData408
def tailRank_73_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData118
theorem rank_eq_73_35 : buildWUTables 73 35 = (baseRank_73_35, tailRank_73_35) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_73_35
private theorem baseStats_73_35 : tailBase 73 35 = (51246, 2615418, 2154324, 144648504) := by decide +kernel
private theorem plateStats_73_35 : tailPlate 73 35 = (1404, 68046) := by decide +kernel
theorem groupStats_176_73_35 : statsWU 176 73 35 = (197262, 20794410, 9231108, 2539529928) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_177_73_35 : statsWU 177 73 35 = (198666, 21042918, 9299154, 2583515844) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_190_73_35 : statsWU 190 73 35 = (216918, 24401286, 10183752, 3201711084) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_192_73_35 : statsWU 192 73 35 = (219726, 24939018, 10319844, 3304687464) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_195_73_35 : statsWU 195 73 35 = (223938, 25756146, 10523982, 3463213104) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_196_73_35 : statsWU 196 73 35 = (225342, 26031330, 10592028, 3517149168) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_199_73_35 : statsWU 199 73 35 = (229554, 26865306, 10796166, 3682279224) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_200_73_35 : statsWU 200 73 35 = (230958, 27146106, 10864212, 3738439224) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_202_73_35 : statsWU 202 73 35 = (233766, 27711918, 11000304, 3852451044) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_202_73_35
theorem groupStats_203_73_35 : statsWU 203 73 35 = (235170, 27996930, 11068350, 3910308480) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_203_73_35
theorem groupStats_206_73_35 : statsWU 206 73 35 = (239382, 28860390, 11272488, 4087320588) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_207_73_35 : statsWU 207 73 35 = (240786, 29151018, 11340534, 4147480584) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_236_73_35 : statsWU 236 73 35 = (281502, 38189970, 13313868, 6156978048) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_237_73_35 : statsWU 237 73 35 = (282906, 38522718, 13381914, 6235839324) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_238_73_35 : statsWU 238 73 35 = (284310, 38856870, 13449960, 6315367500) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_239_73_35 : statsWU 239 73 35 = (285714, 39192426, 13518006, 6395565384) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_240_73_35 : statsWU 240 73 35 = (287118, 39529386, 13586052, 6476435784) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_241_73_35 : statsWU 241 73 35 = (288522, 39867750, 13654098, 6557981508) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_242_73_35 : statsWU 242 73 35 = (289926, 40207518, 13722144, 6640205364) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_244_73_35 : statsWU 244 73 35 = (292734, 40891266, 13858236, 6806698704) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_245_73_35 : statsWU 245 73 35 = (294138, 41235246, 13926282, 6890973804) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_246_73_35 : statsWU 246 73 35 = (295542, 41580630, 13994328, 6975938268) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_247_73_35 : statsWU 247 73 35 = (296946, 41927418, 14062374, 7061594904) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_248_73_35 : statsWU 248 73 35 = (298350, 42275610, 14130420, 7147946520) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_249_73_35 : statsWU 249 73 35 = (299754, 42625206, 14198466, 7234995924) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_250_73_35 : statsWU 250 73 35 = (301158, 42976206, 14266512, 7322745924) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_263_73_35 : statsWU 263 73 35 = (319410, 47666970, 15151110, 8528527800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_73_35
theorem groupStats_264_73_35 : statsWU 264 73 35 = (320814, 48037626, 15219156, 8626380984) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_73_35
theorem groupStats_265_73_35 : statsWU 265 73 35 = (322218, 48409686, 15287202, 8724976884) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_73_35
theorem groupStats_267_73_35 : statsWU 267 73 35 = (325026, 49158018, 15423294, 8924408064) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_268_73_35 : statsWU 268 73 35 = (326430, 49534290, 15491340, 9025248960) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_73_35
theorem groupStats_269_73_35 : statsWU 269 73 35 = (327834, 49911966, 15559386, 9126843804) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_73_35

def baseRank_73_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData409
def tailRank_73_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData125
theorem rank_eq_73_36 : buildWUTables 73 36 = (baseRank_73_36, tailRank_73_36) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_73_36
private theorem baseStats_73_36 : tailBase 73 36 = (51319, 2619378, 2159616, 144871428) := by decide +kernel
private theorem plateStats_73_36 : tailPlate 73 36 = (1406, 68191) := by decide +kernel
theorem groupStats_196_73_36 : statsWU 196 73 36 = (225663, 26068646, 10615300, 3522176224) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_199_73_36 : statsWU 199 73 36 = (229881, 26903810, 10819873, 3687541508) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_200_73_36 : statsWU 200 73 36 = (231287, 27185010, 10888064, 3743781508) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_201_73_36 : statsWU 201 73 36 = (232693, 27467616, 10956255, 3800585314) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_201_73_36
theorem groupStats_202_73_36 : statsWU 202 73 36 = (234099, 27751628, 11024446, 3857955738) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_202_73_36
theorem groupStats_205_73_36 : statsWU 205 73 36 = (238317, 28612100, 11229019, 4033494838) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_206_73_36 : statsWU 206 73 36 = (239723, 28901736, 11297210, 4093159854) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_207_73_36 : statsWU 207 73 36 = (241129, 29192778, 11365401, 4153405548) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_236_73_36 : statsWU 236 73 36 = (281903, 38244606, 13342940, 6165765544) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_237_73_36 : statsWU 237 73 36 = (283309, 38577828, 13411131, 6244739158) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_238_73_36 : statsWU 238 73 36 = (284715, 38912456, 13479322, 6324380622) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_239_73_36 : statsWU 239 73 36 = (286121, 39248490, 13547513, 6404692748) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_240_73_36 : statsWU 240 73 36 = (287527, 39585930, 13615704, 6485678348) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_241_73_36 : statsWU 241 73 36 = (288933, 39924776, 13683895, 6567340234) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_243_73_36 : statsWU 243 73 36 = (291745, 40606686, 13820277, 6732704112) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_244_73_36 : statsWU 244 73 36 = (293151, 40949750, 13888468, 6816411728) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_245_73_36 : statsWU 245 73 36 = (294557, 41294220, 13956659, 6900806878) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_246_73_36 : statsWU 246 73 36 = (295963, 41640096, 14024850, 6985892374) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_247_73_36 : statsWU 247 73 36 = (297369, 41987378, 14093041, 7071671028) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_247_73_36
theorem groupStats_248_73_36 : statsWU 248 73 36 = (298775, 42336066, 14161232, 7158145652) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_249_73_36 : statsWU 249 73 36 = (300181, 42686160, 14229423, 7245319058) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_250_73_36 : statsWU 250 73 36 = (301587, 43037660, 14297614, 7333194058) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_262_73_36 : statsWU 262 73 36 = (318459, 47365328, 15115906, 8443441958) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_263_73_36 : statsWU 263 73 36 = (319865, 47735106, 15184097, 8540693572) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_264_73_36 : statsWU 264 73 36 = (321271, 48106290, 15252288, 8638686148) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_269_73_36 : statsWU 269 73 36 = (328301, 49983300, 15593243, 9139861878) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_73_36

def baseRank_73_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData409
def tailRank_73_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData125
theorem rank_eq_73_37 : buildWUTables 73 37 = (baseRank_73_37, tailRank_73_37) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_73_37
private theorem baseStats_73_37 : tailBase 73 37 = (51319, 2619378, 2159616, 144871428) := by decide +kernel
private theorem plateStats_73_37 : tailPlate 73 37 = (1406, 68191) := by decide +kernel
theorem groupStats_196_73_37 : statsWU 196 73 37 = (225663, 26068646, 10615300, 3522176224) :=
  statsWU_of_cached (by decide) baseStats_73_37 plateStats_73_37 (by decide +kernel)
theorem groupStats_199_73_37 : statsWU 199 73 37 = (229881, 26903810, 10819873, 3687541508) :=
  statsWU_of_cached (by decide) baseStats_73_37 plateStats_73_37 (by decide +kernel)
theorem groupStats_200_73_37 : statsWU 200 73 37 = (231287, 27185010, 10888064, 3743781508) :=
  statsWU_of_cached (by decide) baseStats_73_37 plateStats_73_37 (by decide +kernel)
theorem groupStats_201_73_37 : statsWU 201 73 37 = (232693, 27467616, 10956255, 3800585314) :=
  statsWU_of_cached (by decide) baseStats_73_37 plateStats_73_37 (by decide +kernel)
theorem groupStats_205_73_37 : statsWU 205 73 37 = (238317, 28612100, 11229019, 4033494838) :=
  statsWU_of_cached (by decide) baseStats_73_37 plateStats_73_37 (by decide +kernel)
theorem groupStats_206_73_37 : statsWU 206 73 37 = (239723, 28901736, 11297210, 4093159854) :=
  statsWU_of_cached (by decide) baseStats_73_37 plateStats_73_37 (by decide +kernel)
theorem groupStats_207_73_37 : statsWU 207 73 37 = (241129, 29192778, 11365401, 4153405548) :=
  statsWU_of_cached (by decide) baseStats_73_37 plateStats_73_37 (by decide +kernel)
theorem groupStats_236_73_37 : statsWU 236 73 37 = (281903, 38244606, 13342940, 6165765544) :=
  statsWU_of_cached (by decide) baseStats_73_37 plateStats_73_37 (by decide +kernel)
theorem groupStats_237_73_37 : statsWU 237 73 37 = (283309, 38577828, 13411131, 6244739158) :=
  statsWU_of_cached (by decide) baseStats_73_37 plateStats_73_37 (by decide +kernel)
theorem groupStats_238_73_37 : statsWU 238 73 37 = (284715, 38912456, 13479322, 6324380622) :=
  statsWU_of_cached (by decide) baseStats_73_37 plateStats_73_37 (by decide +kernel)
theorem groupStats_239_73_37 : statsWU 239 73 37 = (286121, 39248490, 13547513, 6404692748) :=
  statsWU_of_cached (by decide) baseStats_73_37 plateStats_73_37 (by decide +kernel)
theorem groupStats_240_73_37 : statsWU 240 73 37 = (287527, 39585930, 13615704, 6485678348) :=
  statsWU_of_cached (by decide) baseStats_73_37 plateStats_73_37 (by decide +kernel)
theorem groupStats_241_73_37 : statsWU 241 73 37 = (288933, 39924776, 13683895, 6567340234) :=
  statsWU_of_cached (by decide) baseStats_73_37 plateStats_73_37 (by decide +kernel)
theorem groupStats_243_73_37 : statsWU 243 73 37 = (291745, 40606686, 13820277, 6732704112) :=
  statsWU_of_cached (by decide) baseStats_73_37 plateStats_73_37 (by decide +kernel)
theorem groupStats_244_73_37 : statsWU 244 73 37 = (293151, 40949750, 13888468, 6816411728) :=
  statsWU_of_cached (by decide) baseStats_73_37 plateStats_73_37 (by decide +kernel)
theorem groupStats_245_73_37 : statsWU 245 73 37 = (294557, 41294220, 13956659, 6900806878) :=
  statsWU_of_cached (by decide) baseStats_73_37 plateStats_73_37 (by decide +kernel)
theorem groupStats_246_73_37 : statsWU 246 73 37 = (295963, 41640096, 14024850, 6985892374) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_73_37
theorem groupStats_247_73_37 : statsWU 247 73 37 = (297369, 41987378, 14093041, 7071671028) :=
  statsWU_of_cached (by decide) baseStats_73_37 plateStats_73_37 (by decide +kernel)
theorem groupStats_248_73_37 : statsWU 248 73 37 = (298775, 42336066, 14161232, 7158145652) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_248_73_37
theorem groupStats_249_73_37 : statsWU 249 73 37 = (300181, 42686160, 14229423, 7245319058) :=
  statsWU_of_cached (by decide) baseStats_73_37 plateStats_73_37 (by decide +kernel)
theorem groupStats_250_73_37 : statsWU 250 73 37 = (301587, 43037660, 14297614, 7333194058) :=
  statsWU_of_cached (by decide) baseStats_73_37 plateStats_73_37 (by decide +kernel)
theorem groupStats_262_73_37 : statsWU 262 73 37 = (318459, 47365328, 15115906, 8443441958) :=
  statsWU_of_cached (by decide) baseStats_73_37 plateStats_73_37 (by decide +kernel)
theorem groupStats_263_73_37 : statsWU 263 73 37 = (319865, 47735106, 15184097, 8540693572) :=
  statsWU_of_cached (by decide) baseStats_73_37 plateStats_73_37 (by decide +kernel)
theorem groupStats_264_73_37 : statsWU 264 73 37 = (321271, 48106290, 15252288, 8638686148) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_73_37

def baseRank_74_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData410
def tailRank_74_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData105
theorem rank_eq_74_33 : buildWUTables 74 33 = (baseRank_74_33, tailRank_74_33) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_74_33
private theorem baseStats_74_33 : tailBase 74 33 = (52836, 2732359, 2237319, 153177871) := by decide +kernel
private theorem plateStats_74_33 : tailPlate 74 33 = (1428, 69853) := by decide +kernel
theorem groupStats_194_74_33 : statsWU 194 74 33 = (225624, 25885951, 10689532, 3466560559) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_194_74_33
theorem groupStats_196_74_33 : statsWU 196 74 33 = (228480, 26444299, 10829238, 3575718307) :=
  statsWU_of_cached (by decide) baseStats_74_33 plateStats_74_33 (by decide +kernel)
theorem groupStats_199_74_33 : statsWU 199 74 33 = (232764, 27292531, 11038797, 3743671099) :=
  statsWU_of_cached (by decide) baseStats_74_33 plateStats_74_33 (by decide +kernel)
theorem groupStats_200_74_33 : statsWU 200 74 33 = (234192, 27578131, 11108650, 3800791099) :=
  statsWU_of_cached (by decide) baseStats_74_33 plateStats_74_33 (by decide +kernel)
theorem groupStats_203_74_33 : statsWU 203 74 33 = (238476, 28443499, 11318209, 3975598291) :=
  statsWU_of_cached (by decide) baseStats_74_33 plateStats_74_33 (by decide +kernel)
theorem groupStats_205_74_33 : statsWU 205 74 33 = (241332, 29027551, 11457915, 4095037639) :=
  statsWU_of_cached (by decide) baseStats_74_33 plateStats_74_33 (by decide +kernel)
theorem groupStats_232_74_33 : statsWU 232 74 33 = (279888, 37471315, 13343946, 5946561019) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_232_74_33
theorem groupStats_233_74_33 : statsWU 233 74 33 = (281316, 37804039, 13413799, 6024085711) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_233_74_33
theorem groupStats_238_74_33 : statsWU 238 74 33 = (288456, 39489079, 13763064, 6421769431) :=
  statsWU_of_cached (by decide) baseStats_74_33 plateStats_74_33 (by decide +kernel)
theorem groupStats_239_74_33 : statsWU 239 74 33 = (289884, 39830371, 13832917, 6503338219) :=
  statsWU_of_cached (by decide) baseStats_74_33 plateStats_74_33 (by decide +kernel)
theorem groupStats_240_74_33 : statsWU 240 74 33 = (291312, 40173091, 13902770, 6585591019) :=
  statsWU_of_cached (by decide) baseStats_74_33 plateStats_74_33 (by decide +kernel)
theorem groupStats_241_74_33 : statsWU 241 74 33 = (292740, 40517239, 13972623, 6668530687) :=
  statsWU_of_cached (by decide) baseStats_74_33 plateStats_74_33 (by decide +kernel)
theorem groupStats_242_74_33 : statsWU 242 74 33 = (294168, 40862815, 14042476, 6752160079) :=
  statsWU_of_cached (by decide) baseStats_74_33 plateStats_74_33 (by decide +kernel)
theorem groupStats_243_74_33 : statsWU 243 74 33 = (295596, 41209819, 14112329, 6836482051) :=
  statsWU_of_cached (by decide) baseStats_74_33 plateStats_74_33 (by decide +kernel)
theorem groupStats_244_74_33 : statsWU 244 74 33 = (297024, 41558251, 14182182, 6921499459) :=
  statsWU_of_cached (by decide) baseStats_74_33 plateStats_74_33 (by decide +kernel)
theorem groupStats_245_74_33 : statsWU 245 74 33 = (298452, 41908111, 14252035, 7007215159) :=
  statsWU_of_cached (by decide) baseStats_74_33 plateStats_74_33 (by decide +kernel)
theorem groupStats_246_74_33 : statsWU 246 74 33 = (299880, 42259399, 14321888, 7093632007) :=
  statsWU_of_cached (by decide) baseStats_74_33 plateStats_74_33 (by decide +kernel)
theorem groupStats_247_74_33 : statsWU 247 74 33 = (301308, 42612115, 14391741, 7180752859) :=
  statsWU_of_cached (by decide) baseStats_74_33 plateStats_74_33 (by decide +kernel)
theorem groupStats_248_74_33 : statsWU 248 74 33 = (302736, 42966259, 14461594, 7268580571) :=
  statsWU_of_cached (by decide) baseStats_74_33 plateStats_74_33 (by decide +kernel)
theorem groupStats_249_74_33 : statsWU 249 74 33 = (304164, 43321831, 14531447, 7357117999) :=
  statsWU_of_cached (by decide) baseStats_74_33 plateStats_74_33 (by decide +kernel)
theorem groupStats_250_74_33 : statsWU 250 74 33 = (305592, 43678831, 14601300, 7446367999) :=
  statsWU_of_cached (by decide) baseStats_74_33 plateStats_74_33 (by decide +kernel)
theorem groupStats_251_74_33 : statsWU 251 74 33 = (307020, 44037259, 14671153, 7536333427) :=
  statsWU_of_cached (by decide) baseStats_74_33 plateStats_74_33 (by decide +kernel)
theorem groupStats_252_74_33 : statsWU 252 74 33 = (308448, 44397115, 14741006, 7627017139) :=
  statsWU_of_cached (by decide) baseStats_74_33 plateStats_74_33 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece7

section BundlePiece8

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q8 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_74_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData411
def tailRank_74_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData112
theorem rank_eq_74_34 : buildWUTables 74 34 = (baseRank_74_34, tailRank_74_34) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_74_34
private theorem baseStats_74_34 : tailBase 74 34 = (53095, 2746590, 2255680, 153989850) := by decide +kernel
private theorem plateStats_74_34 : tailPlate 74 34 = (1435, 70350) := by decide +kernel
theorem groupStats_188_74_34 : statsWU 188 74 34 = (218120, 24364865, 10345930, 3167841425) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_188_74_34
theorem groupStats_189_74_34 : statsWU 189 74 34 = (219555, 24636080, 10416280, 3219101060) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_189_74_34
theorem groupStats_190_74_34 : statsWU 190 74 34 = (220990, 24908730, 10486630, 3270904560) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_190_74_34
theorem groupStats_191_74_34 : statsWU 191 74 34 = (222425, 25182815, 10556980, 3323254795) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_192_74_34 : statsWU 192 74 34 = (223860, 25458335, 10627330, 3376154635) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_193_74_34 : statsWU 193 74 34 = (225295, 25735290, 10697680, 3429606950) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_194_74_34 : statsWU 194 74 34 = (226730, 26013680, 10768030, 3483614610) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_195_74_34 : statsWU 195 74 34 = (228165, 26293505, 10838380, 3538180485) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_196_74_34 : statsWU 196 74 34 = (229600, 26574765, 10908730, 3593307445) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_197_74_34 : statsWU 197 74 34 = (231035, 26857460, 10979080, 3648998360) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_198_74_34 : statsWU 198 74 34 = (232470, 27141590, 11049430, 3705256100) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_199_74_34 : statsWU 199 74 34 = (233905, 27427155, 11119780, 3762083535) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_200_74_34 : statsWU 200 74 34 = (235340, 27714155, 11190130, 3819483535) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_201_74_34 : statsWU 201 74 34 = (236775, 28002590, 11260480, 3877458970) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_202_74_34 : statsWU 202 74 34 = (238210, 28292460, 11330830, 3936012710) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_203_74_34 : statsWU 203 74 34 = (239645, 28583765, 11401180, 3995147625) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_204_74_34 : statsWU 204 74 34 = (241080, 28876505, 11471530, 4054866585) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_205_74_34 : statsWU 205 74 34 = (242515, 29170680, 11541880, 4115172460) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_231_74_34 : statsWU 231 74 34 = (279825, 37322915, 13370980, 5898534495) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_231_74_34
theorem groupStats_232_74_34 : statsWU 232 74 34 = (281260, 37655835, 13441330, 5975771935) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_232_74_34
theorem groupStats_237_74_34 : statsWU 237 74 34 = (288435, 39341960, 13793080, 6372025660) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_239_74_34 : statsWU 239 74 34 = (291305, 40026455, 13933780, 6535278435) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_240_74_34 : statsWU 240 74 34 = (292740, 40370855, 14004130, 6617934435) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_241_74_34 : statsWU 241 74 34 = (294175, 40716690, 14074480, 6701280670) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_242_74_34 : statsWU 242 74 34 = (295610, 41063960, 14144830, 6785320010) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_243_74_34 : statsWU 243 74 34 = (297045, 41412665, 14215180, 6870055325) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_244_74_34 : statsWU 244 74 34 = (298480, 41762805, 14285530, 6955489485) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_245_74_34 : statsWU 245 74 34 = (299915, 42114380, 14355880, 7041625360) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_246_74_34 : statsWU 246 74 34 = (301350, 42467390, 14426230, 7128465820) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_247_74_34 : statsWU 247 74 34 = (302785, 42821835, 14496580, 7216013735) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_248_74_34 : statsWU 248 74 34 = (304220, 43177715, 14566930, 7304271975) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_249_74_34 : statsWU 249 74 34 = (305655, 43535030, 14637280, 7393243410) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_250_74_34 : statsWU 250 74 34 = (307090, 43893780, 14707630, 7482930910) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_251_74_34 : statsWU 251 74 34 = (308525, 44253965, 14777980, 7573337345) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_255_74_34 : statsWU 255 74 34 = (314265, 45709055, 15059380, 7942209835) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_74_34
theorem groupStats_264_74_34 : statsWU 264 74 34 = (327180, 49066955, 15692530, 8815349935) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_265_74_34 : statsWU 265 74 34 = (328615, 49447230, 15762880, 8916122810) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_74_34
theorem groupStats_266_74_34 : statsWU 266 74 34 = (330050, 49828940, 15833230, 9017657670) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_266_74_34
theorem groupStats_268_74_34 : statsWU 268 74 34 = (332920, 50596665, 15973930, 9223024825) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_269_74_34 : statsWU 269 74 34 = (334355, 50982680, 16044280, 9326862860) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_74_34
theorem groupStats_270_74_34 : statsWU 270 74 34 = (335790, 51370130, 16114630, 9431474360) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_74_34
theorem groupStats_271_74_34 : statsWU 271 74 34 = (337225, 51759015, 16184980, 9536862195) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_74_34

def baseRank_74_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData412
def tailRank_74_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData119
theorem rank_eq_74_35 : buildWUTables 74 35 = (baseRank_74_35, tailRank_74_35) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_74_35
private theorem baseStats_74_35 : tailBase 74 35 = (53280, 2756760, 2268990, 154570200) := by decide +kernel
private theorem plateStats_74_35 : tailPlate 74 35 = (1440, 70710) := by decide +kernel
theorem groupStats_187_74_35 : statsWU 187 74 35 = (217440, 24179640, 10329930, 3128027640) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_187_74_35
theorem groupStats_188_74_35 : statsWU 188 74 35 = (218880, 24450360, 10400640, 3178923000) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_188_74_35
theorem groupStats_189_74_35 : statsWU 189 74 35 = (220320, 24722520, 10471350, 3230361240) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_189_74_35
theorem groupStats_190_74_35 : statsWU 190 74 35 = (221760, 24996120, 10542060, 3282345240) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_191_74_35 : statsWU 191 74 35 = (223200, 25271160, 10612770, 3334877880) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_192_74_35 : statsWU 192 74 35 = (224640, 25547640, 10683480, 3387962040) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_193_74_35 : statsWU 193 74 35 = (226080, 25825560, 10754190, 3441600600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_193_74_35
theorem groupStats_194_74_35 : statsWU 194 74 35 = (227520, 26104920, 10824900, 3495796440) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_195_74_35 : statsWU 195 74 35 = (228960, 26385720, 10895610, 3550552440) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_196_74_35 : statsWU 196 74 35 = (230400, 26667960, 10966320, 3605871480) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_197_74_35 : statsWU 197 74 35 = (231840, 26951640, 11037030, 3661756440) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_198_74_35 : statsWU 198 74 35 = (233280, 27236760, 11107740, 3718210200) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_199_74_35 : statsWU 199 74 35 = (234720, 27523320, 11178450, 3775235640) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_200_74_35 : statsWU 200 74 35 = (236160, 27811320, 11249160, 3832835640) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_201_74_35 : statsWU 201 74 35 = (237600, 28100760, 11319870, 3891013080) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_202_74_35 : statsWU 202 74 35 = (239040, 28391640, 11390580, 3949770840) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_203_74_35 : statsWU 203 74 35 = (240480, 28683960, 11461290, 4009111800) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_204_74_35 : statsWU 204 74 35 = (241920, 28977720, 11532000, 4069038840) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_231_74_35 : statsWU 231 74 35 = (280800, 37453560, 13441170, 5919130680) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_231_74_35
theorem groupStats_232_74_35 : statsWU 232 74 35 = (282240, 37787640, 13511880, 5996637240) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_239_74_35 : statsWU 239 74 35 = (292320, 40166520, 14006850, 6558093240) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_240_74_35 : statsWU 240 74 35 = (293760, 40512120, 14077560, 6641037240) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_241_74_35 : statsWU 241 74 35 = (295200, 40859160, 14148270, 6724673880) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_242_74_35 : statsWU 242 74 35 = (296640, 41207640, 14218980, 6809006040) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_244_74_35 : statsWU 244 74 35 = (299520, 41908920, 14360400, 6979768440) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_245_74_35 : statsWU 245 74 35 = (300960, 42261720, 14431110, 7066204440) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_246_74_35 : statsWU 246 74 35 = (302400, 42615960, 14501820, 7153347480) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_247_74_35 : statsWU 247 74 35 = (303840, 42971640, 14572530, 7241200440) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_248_74_35 : statsWU 248 74 35 = (305280, 43328760, 14643240, 7329766200) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_249_74_35 : statsWU 249 74 35 = (306720, 43687320, 14713950, 7419047640) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_264_74_35 : statsWU 264 74 35 = (328320, 49238520, 15774600, 8846109240) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_74_35
theorem groupStats_265_74_35 : statsWU 265 74 35 = (329760, 49620120, 15845310, 8947233240) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_74_35
theorem groupStats_266_74_35 : statsWU 266 74 35 = (331200, 50003160, 15916020, 9049121880) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_267_74_35 : statsWU 267 74 35 = (332640, 50387640, 15986730, 9151778040) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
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
theorem groupStats_187_74_36 : statsWU 187 74 36 = (217893, 24230375, 10362997, 3134570699) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_187_74_36
theorem groupStats_188_74_36 : statsWU 188 74 36 = (219336, 24501659, 10433926, 3185572091) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_188_74_36
theorem groupStats_189_74_36 : statsWU 189 74 36 = (220779, 24774386, 10504855, 3237117494) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_189_74_36
theorem groupStats_190_74_36 : statsWU 190 74 36 = (222222, 25048556, 10575784, 3289209794) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_191_74_36 : statsWU 191 74 36 = (223665, 25324169, 10646713, 3341851877) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_192_74_36 : statsWU 192 74 36 = (225108, 25601225, 10717642, 3395046629) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_193_74_36 : statsWU 193 74 36 = (226551, 25879724, 10788571, 3448796936) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_194_74_36 : statsWU 194 74 36 = (227994, 26159666, 10859500, 3503105684) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_195_74_36 : statsWU 195 74 36 = (229437, 26441051, 10930429, 3557975759) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_196_74_36 : statsWU 196 74 36 = (230880, 26723879, 11001358, 3613410047) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_197_74_36 : statsWU 197 74 36 = (232323, 27008150, 11072287, 3669411434) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_198_74_36 : statsWU 198 74 36 = (233766, 27293864, 11143216, 3725982806) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_199_74_36 : statsWU 199 74 36 = (235209, 27581021, 11214145, 3783127049) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_200_74_36 : statsWU 200 74 36 = (236652, 27869621, 11285074, 3840847049) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_201_74_36 : statsWU 201 74 36 = (238095, 28159664, 11356003, 3899145692) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_202_74_36 : statsWU 202 74 36 = (239538, 28451150, 11426932, 3958025864) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_203_74_36 : statsWU 203 74 36 = (240981, 28744079, 11497861, 4017490451) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_226_74_36 : statsWU 226 74 36 = (274170, 35879714, 13129228, 5553112292) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_239_74_36 : statsWU 239 74 36 = (292929, 40250561, 14051305, 6571782269) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_240_74_36 : statsWU 240 74 36 = (294372, 40596881, 14122234, 6654899069) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_241_74_36 : statsWU 241 74 36 = (295815, 40944644, 14193163, 6738709952) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_242_74_36 : statsWU 242 74 36 = (297258, 41293850, 14264092, 6823217804) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_244_74_36 : statsWU 244 74 36 = (300144, 41996591, 14405950, 6994335959) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_245_74_36 : statsWU 245 74 36 = (301587, 42350126, 14476879, 7080952034) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_246_74_36 : statsWU 246 74 36 = (303030, 42705104, 14547808, 7168276622) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_247_74_36 : statsWU 247 74 36 = (304473, 43061525, 14618737, 7256312609) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_248_74_36 : statsWU 248 74 36 = (305916, 43419389, 14689666, 7345062881) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_259_74_36 : statsWU 259 74 36 = (321789, 47451131, 15469885, 8369284079) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_74_36

def baseRank_74_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData414
def tailRank_74_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData133
theorem rank_eq_74_37 : buildWUTables 74 37 = (baseRank_74_37, tailRank_74_37) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_74_37
private theorem baseStats_74_37 : tailBase 74 37 = (53428, 2764899, 2279829, 155034699) := by decide +kernel
private theorem plateStats_74_37 : tailPlate 74 37 = (1444, 71003) := by decide +kernel
theorem groupStats_187_74_37 : statsWU 187 74 37 = (218044, 24247287, 10374171, 3136751743) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_187_74_37
theorem groupStats_188_74_37 : statsWU 188 74 37 = (219488, 24518759, 10445174, 3187788479) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_188_74_37
theorem groupStats_189_74_37 : statsWU 189 74 37 = (220932, 24791675, 10516177, 3239369603) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_190_74_37 : statsWU 190 74 37 = (222376, 25066035, 10587180, 3291498003) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_191_74_37 : statsWU 191 74 37 = (223820, 25341839, 10658183, 3344176567) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_192_74_37 : statsWU 192 74 37 = (225264, 25619087, 10729186, 3397408183) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_193_74_37 : statsWU 193 74 37 = (226708, 25897779, 10800189, 3451195739) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_194_74_37 : statsWU 194 74 37 = (228152, 26177915, 10871192, 3505542123) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_195_74_37 : statsWU 195 74 37 = (229596, 26459495, 10942195, 3560450223) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_196_74_37 : statsWU 196 74 37 = (231040, 26742519, 11013198, 3615922927) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_197_74_37 : statsWU 197 74 37 = (232484, 27026987, 11084201, 3671963123) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_198_74_37 : statsWU 198 74 37 = (233928, 27312899, 11155204, 3728573699) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_201_74_37 : statsWU 201 74 37 = (238260, 28179299, 11368213, 3901856587) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_202_74_37 : statsWU 202 74 37 = (239704, 28470987, 11439216, 3960777563) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_203_74_37 : statsWU 203 74 37 = (241148, 28764119, 11510219, 4020283359) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_225_74_37 : statsWU 225 74 37 = (272916, 35578355, 13072285, 5483215643) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_225_74_37
theorem groupStats_239_74_37 : statsWU 239 74 37 = (293132, 40278575, 14066327, 6576345303) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_240_74_37 : statsWU 240 74 37 = (294576, 40625135, 14137330, 6659519703) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_241_74_37 : statsWU 241 74 37 = (296020, 40973139, 14208333, 6743388667) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_242_74_37 : statsWU 242 74 37 = (297464, 41322587, 14279336, 6827955083) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_244_74_37 : statsWU 244 74 37 = (300352, 42025815, 14421342, 6999191823) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_245_74_37 : statsWU 245 74 37 = (301796, 42379595, 14492345, 7085867923) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_246_74_37 : statsWU 246 74 37 = (303240, 42734819, 14563348, 7173253027) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_247_74_37 : statsWU 247 74 37 = (304684, 43091487, 14634351, 7261350023) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_248_74_37 : statsWU 248 74 37 = (306128, 43449599, 14705354, 7350161799) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_266_74_37 : statsWU 266 74 37 = (332120, 50142539, 15983408, 9074293467) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_74_37

def baseRank_75_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData415
def tailRank_75_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData113
theorem rank_eq_75_34 : buildWUTables 75 34 = (baseRank_75_34, tailRank_75_34) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_75_34
private theorem baseStats_75_34 : tailBase 75 34 = (55125, 2890265, 2370655, 164248735) := by decide +kernel
private theorem plateStats_75_34 : tailPlate 75 34 = (1470, 72975) := by decide +kernel
theorem groupStats_184_75_34 : statsWU 184 75 34 = (216825, 23830415, 10397905, 3039032185) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_185_75_34 : statsWU 185 75 34 = (218295, 24102365, 10470880, 3089342935) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_185_75_34
theorem groupStats_186_75_34 : statsWU 186 75 34 = (219765, 24375785, 10543855, 3140199055) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_186_75_34
theorem groupStats_194_75_34 : statsWU 194 75 34 = (231525, 26616065, 11127655, 3567034135) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_200_75_34 : statsWU 200 75 34 = (240345, 28358015, 11565505, 3911094985) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_201_75_34 : statsWU 201 75 34 = (241815, 28653485, 11638480, 3970484455) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_203_75_34 : statsWU 203 75 34 = (244755, 29248835, 11784430, 4091043565) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_204_75_34 : statsWU 204 75 34 = (246225, 29548715, 11857405, 4152219085) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_205_75_34 : statsWU 205 75 34 = (247695, 29850065, 11930380, 4213995835) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_206_75_34 : statsWU 206 75 34 = (249165, 30152885, 12003355, 4276376755) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_207_75_34 : statsWU 207 75 34 = (250635, 30457175, 12076330, 4339364785) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_208_75_34 : statsWU 208 75 34 = (252105, 30762935, 12149305, 4402962865) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_209_75_34 : statsWU 209 75 34 = (253575, 31070165, 12222280, 4467173935) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_210_75_34 : statsWU 210 75 34 = (255045, 31378865, 12295255, 4532000935) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_217_75_34 : statsWU 217 75 34 = (265335, 33580925, 12806080, 5003282935) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_217_75_34
theorem groupStats_235_75_34 : statsWU 235 75 34 = (291795, 39574115, 14119630, 6361452685) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_239_75_34 : statsWU 239 75 34 = (297675, 40970615, 14411530, 6693128785) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_239_75_34
theorem groupStats_240_75_34 : statsWU 240 75 34 = (299145, 41323415, 14484505, 6777800785) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_244_75_34 : statsWU 244 75 34 = (305025, 42749315, 14776405, 7123588885) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_249_75_34 : statsWU 249 75 34 = (312375, 44564765, 15141280, 7572019735) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_249_75_34
theorem groupStats_250_75_34 : statsWU 250 75 34 = (313845, 44932265, 15214255, 7663894735) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_268_75_34 : statsWU 268 75 34 = (340305, 51798635, 16527805, 9446429965) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_269_75_34 : statsWU 269 75 34 = (341775, 52194065, 16600780, 9552800635) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_75_34
theorem groupStats_271_75_34 : statsWU 271 75 34 = (344715, 52989335, 16746730, 9767921905) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_75_34
theorem groupStats_272_75_34 : statsWU 272 75 34 = (346185, 53389175, 16819705, 9876678385) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_75_34


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece8

section BundlePiece9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q9 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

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
theorem groupStats_198_75_35 : statsWU 198 75 35 = (238374, 27885576, 11489790, 3809622174) :=
  statsWU_of_cached (by decide) baseStats_75_35 plateStats_75_35 (by decide +kernel)
theorem groupStats_201_75_35 : statsWU 201 75 35 = (242802, 28771176, 11710020, 3986745126) :=
  statsWU_of_cached (by decide) baseStats_75_35 plateStats_75_35 (by decide +kernel)
theorem groupStats_204_75_35 : statsWU 204 75 35 = (247230, 29670060, 11930250, 4169221530) :=
  statsWU_of_cached (by decide) baseStats_75_35 plateStats_75_35 (by decide +kernel)
theorem groupStats_206_75_35 : statsWU 206 75 35 = (250182, 30276696, 12077070, 4293885966) :=
  statsWU_of_cached (by decide) baseStats_75_35 plateStats_75_35 (by decide +kernel)
theorem groupStats_207_75_35 : statsWU 207 75 35 = (251658, 30582228, 12150480, 4357131090) :=
  statsWU_of_cached (by decide) baseStats_75_35 plateStats_75_35 (by decide +kernel)
theorem groupStats_208_75_35 : statsWU 208 75 35 = (253134, 30889236, 12223890, 4420988754) :=
  statsWU_of_cached (by decide) baseStats_75_35 plateStats_75_35 (by decide +kernel)
theorem groupStats_243_75_35 : statsWU 243 75 35 = (304794, 42564396, 14793240, 7064844234) :=
  statsWU_of_cached (by decide) baseStats_75_35 plateStats_75_35 (by decide +kernel)
theorem groupStats_248_75_35 : statsWU 248 75 35 = (312174, 44379876, 15160290, 7511467074) :=
  statsWU_of_cached (by decide) baseStats_75_35 plateStats_75_35 (by decide +kernel)
theorem groupStats_249_75_35 : statsWU 249 75 35 = (313650, 44747400, 15233700, 7602980550) :=
  statsWU_of_cached (by decide) baseStats_75_35 plateStats_75_35 (by decide +kernel)
theorem groupStats_254_75_35 : statsWU 254 75 35 = (321030, 46607160, 15600750, 8071654830) :=
  statsWU_of_cached (by decide) baseStats_75_35 plateStats_75_35 (by decide +kernel)
theorem groupStats_267_75_35 : statsWU 267 75 35 = (340218, 51615228, 16555080, 9379029210) :=
  statsWU_of_cached (by decide) baseStats_75_35 plateStats_75_35 (by decide +kernel)
theorem groupStats_268_75_35 : statsWU 268 75 35 = (341694, 52010796, 16628490, 9485041434) :=
  statsWU_of_cached (by decide) baseStats_75_35 plateStats_75_35 (by decide +kernel)
theorem groupStats_271_75_35 : statsWU 271 75 35 = (346122, 53206356, 16848720, 9807845586) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_75_35

def baseRank_75_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData417
def tailRank_75_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData127
theorem rank_eq_75_36 : buildWUTables 75 36 = (baseRank_75_36, tailRank_75_36) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_75_36
private theorem baseStats_75_36 : tailBase 75 36 = (55500, 2911160, 2397970, 165457340) := by decide +kernel
private theorem plateStats_75_36 : tailPlate 75 36 = (1480, 73704) := by decide +kernel
theorem groupStats_184_75_36 : statsWU 184 75 36 = (218300, 23993760, 10505410, 3059797140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_184_75_36
theorem groupStats_200_75_36 : statsWU 200 75 36 = (241980, 28552160, 11684674, 3937792340) :=
  statsWU_of_cached (by decide) baseStats_75_36 plateStats_75_36 (by decide +kernel)
theorem groupStats_206_75_36 : statsWU 206 75 36 = (250860, 30359240, 12126898, 4305559020) :=
  statsWU_of_cached (by decide) baseStats_75_36 plateStats_75_36 (by decide +kernel)
theorem groupStats_207_75_36 : statsWU 207 75 36 = (252340, 30665600, 12200602, 4368975540) :=
  statsWU_of_cached (by decide) baseStats_75_36 plateStats_75_36 (by decide +kernel)
theorem groupStats_208_75_36 : statsWU 208 75 36 = (253820, 30973440, 12274306, 4433006260) :=
  statsWU_of_cached (by decide) baseStats_75_36 plateStats_75_36 (by decide +kernel)
theorem groupStats_248_75_36 : statsWU 248 75 36 = (313020, 44500640, 15222466, 7531859860) :=
  statsWU_of_cached (by decide) baseStats_75_36 plateStats_75_36 (by decide +kernel)
theorem groupStats_254_75_36 : statsWU 254 75 36 = (321900, 46733960, 15664690, 8093565740) :=
  statsWU_of_cached (by decide) baseStats_75_36 plateStats_75_36 (by decide +kernel)

def baseRank_75_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData418
def tailRank_75_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData134
theorem rank_eq_75_37 : buildWUTables 75 37 = (baseRank_75_37, tailRank_75_37) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_75_37
private theorem baseStats_75_37 : tailBase 75 37 = (55575, 2915341, 2403557, 165699209) := by decide +kernel
private theorem plateStats_75_37 : tailPlate 75 37 = (1482, 73853) := by decide +kernel
theorem groupStats_183_75_37 : statsWU 183 75 37 = (217113, 23753743, 10453534, 3013775687) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_206_75_37 : statsWU 206 75 37 = (251199, 30400513, 12152153, 4311395621) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_207_75_37 : statsWU 207 75 37 = (252681, 30707287, 12226006, 4374897839) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_208_75_37 : statsWU 208 75 37 = (254163, 31015543, 12299859, 4439015087) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_209_75_37 : statsWU 209 75 37 = (255645, 31325281, 12373712, 4503750329) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_243_75_37 : statsWU 243 75 37 = (306033, 42738163, 14884714, 7093617947) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_248_75_37 : statsWU 248 75 37 = (313443, 44561023, 15253979, 7542056327) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_257_75_37 : statsWU 257 75 37 = (326781, 47935537, 15918656, 8395897289) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_258_75_37 : statsWU 258 75 37 = (328263, 48317893, 15992509, 8494545137) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_75_37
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
theorem groupStats_264_75_37 : statsWU 264 75 37 = (337155, 50643151, 16435627, 9102626039) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_265_75_37 : statsWU 265 75 37 = (338637, 51035881, 16509480, 9206699489) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_266_75_37 : statsWU 266 75 37 = (340119, 51430093, 16583333, 9311559881) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_267_75_37 : statsWU 267 75 37 = (341601, 51825787, 16657186, 9417210179) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_268_75_37 : statsWU 268 75 37 = (343083, 52222963, 16731039, 9523653347) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_269_75_37 : statsWU 269 75 37 = (344565, 52621621, 16804892, 9630892349) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_270_75_37 : statsWU 270 75 37 = (346047, 53021761, 16878745, 9738930149) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_271_75_37 : statsWU 271 75 37 = (347529, 53423383, 16952598, 9847769711) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_272_75_37 : statsWU 272 75 37 = (349011, 53826487, 17026451, 9957413999) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_273_75_37 : statsWU 273 75 37 = (350493, 54231073, 17100304, 10067865977) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_274_75_37 : statsWU 274 75 37 = (351975, 54637141, 17174157, 10179128609) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)

def baseRank_75_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData418
def tailRank_75_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData134
theorem rank_eq_75_38 : buildWUTables 75 38 = (baseRank_75_38, tailRank_75_38) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_75_38
private theorem baseStats_75_38 : tailBase 75 38 = (55575, 2915341, 2403557, 165699209) := by decide +kernel
private theorem plateStats_75_38 : tailPlate 75 38 = (1482, 73853) := by decide +kernel
theorem groupStats_243_75_38 : statsWU 243 75 38 = (306033, 42738163, 14884714, 7093617947) :=
  statsWU_of_cached (by decide) baseStats_75_38 plateStats_75_38 (by decide +kernel)
theorem groupStats_257_75_38 : statsWU 257 75 38 = (326781, 47935537, 15918656, 8395897289) :=
  statsWU_of_cached (by decide) baseStats_75_38 plateStats_75_38 (by decide +kernel)
theorem groupStats_258_75_38 : statsWU 258 75 38 = (328263, 48317893, 15992509, 8494545137) :=
  statsWU_of_cached (by decide) baseStats_75_38 plateStats_75_38 (by decide +kernel)
theorem groupStats_259_75_38 : statsWU 259 75 38 = (329745, 48701731, 16066362, 8593959179) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_75_38
theorem groupStats_260_75_38 : statsWU 260 75 38 = (331227, 49087051, 16140215, 8694142379) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_75_38
theorem groupStats_261_75_38 : statsWU 261 75 38 = (332709, 49473853, 16214068, 8795097701) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_75_38
theorem groupStats_262_75_38 : statsWU 262 75 38 = (334191, 49862137, 16287921, 8896828109) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_75_38
theorem groupStats_263_75_38 : statsWU 263 75 38 = (335673, 50251903, 16361774, 8999336567) :=
  statsWU_of_cached (by decide) baseStats_75_38 plateStats_75_38 (by decide +kernel)
theorem groupStats_264_75_38 : statsWU 264 75 38 = (337155, 50643151, 16435627, 9102626039) :=
  statsWU_of_cached (by decide) baseStats_75_38 plateStats_75_38 (by decide +kernel)
theorem groupStats_265_75_38 : statsWU 265 75 38 = (338637, 51035881, 16509480, 9206699489) :=
  statsWU_of_cached (by decide) baseStats_75_38 plateStats_75_38 (by decide +kernel)
theorem groupStats_266_75_38 : statsWU 266 75 38 = (340119, 51430093, 16583333, 9311559881) :=
  statsWU_of_cached (by decide) baseStats_75_38 plateStats_75_38 (by decide +kernel)
theorem groupStats_267_75_38 : statsWU 267 75 38 = (341601, 51825787, 16657186, 9417210179) :=
  statsWU_of_cached (by decide) baseStats_75_38 plateStats_75_38 (by decide +kernel)
theorem groupStats_268_75_38 : statsWU 268 75 38 = (343083, 52222963, 16731039, 9523653347) :=
  statsWU_of_cached (by decide) baseStats_75_38 plateStats_75_38 (by decide +kernel)
theorem groupStats_269_75_38 : statsWU 269 75 38 = (344565, 52621621, 16804892, 9630892349) :=
  statsWU_of_cached (by decide) baseStats_75_38 plateStats_75_38 (by decide +kernel)
theorem groupStats_270_75_38 : statsWU 270 75 38 = (346047, 53021761, 16878745, 9738930149) :=
  statsWU_of_cached (by decide) baseStats_75_38 plateStats_75_38 (by decide +kernel)
theorem groupStats_271_75_38 : statsWU 271 75 38 = (347529, 53423383, 16952598, 9847769711) :=
  statsWU_of_cached (by decide) baseStats_75_38 plateStats_75_38 (by decide +kernel)
theorem groupStats_272_75_38 : statsWU 272 75 38 = (349011, 53826487, 17026451, 9957413999) :=
  statsWU_of_cached (by decide) baseStats_75_38 plateStats_75_38 (by decide +kernel)
theorem groupStats_273_75_38 : statsWU 273 75 38 = (350493, 54231073, 17100304, 10067865977) :=
  statsWU_of_cached (by decide) baseStats_75_38 plateStats_75_38 (by decide +kernel)
theorem groupStats_274_75_38 : statsWU 274 75 38 = (351975, 54637141, 17174157, 10179128609) :=
  statsWU_of_cached (by decide) baseStats_75_38 plateStats_75_38 (by decide +kernel)

def baseRank_75_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData418
def tailRank_75_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData134
theorem rank_eq_75_39 : buildWUTables 75 39 = (baseRank_75_39, tailRank_75_39) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_75_39
private theorem baseStats_75_39 : tailBase 75 39 = (55575, 2915341, 2403557, 165699209) := by decide +kernel
private theorem plateStats_75_39 : tailPlate 75 39 = (1482, 73853) := by decide +kernel
theorem groupStats_243_75_39 : statsWU 243 75 39 = (306033, 42738163, 14884714, 7093617947) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)
theorem groupStats_257_75_39 : statsWU 257 75 39 = (326781, 47935537, 15918656, 8395897289) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)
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
theorem groupStats_263_75_39 : statsWU 263 75 39 = (335673, 50251903, 16361774, 8999336567) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)
theorem groupStats_264_75_39 : statsWU 264 75 39 = (337155, 50643151, 16435627, 9102626039) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)
theorem groupStats_265_75_39 : statsWU 265 75 39 = (338637, 51035881, 16509480, 9206699489) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)
theorem groupStats_266_75_39 : statsWU 266 75 39 = (340119, 51430093, 16583333, 9311559881) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)
theorem groupStats_267_75_39 : statsWU 267 75 39 = (341601, 51825787, 16657186, 9417210179) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)
theorem groupStats_268_75_39 : statsWU 268 75 39 = (343083, 52222963, 16731039, 9523653347) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)
theorem groupStats_269_75_39 : statsWU 269 75 39 = (344565, 52621621, 16804892, 9630892349) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)
theorem groupStats_270_75_39 : statsWU 270 75 39 = (346047, 53021761, 16878745, 9738930149) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)
theorem groupStats_271_75_39 : statsWU 271 75 39 = (347529, 53423383, 16952598, 9847769711) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)
theorem groupStats_272_75_39 : statsWU 272 75 39 = (349011, 53826487, 17026451, 9957413999) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)
theorem groupStats_273_75_39 : statsWU 273 75 39 = (350493, 54231073, 17100304, 10067865977) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece9

section BundlePiece10

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q10 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_75_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData418
def tailRank_75_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData134
theorem rank_eq_75_40 : buildWUTables 75 40 = (baseRank_75_40, tailRank_75_40) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_75_40
private theorem baseStats_75_40 : tailBase 75 40 = (55575, 2915341, 2403557, 165699209) := by decide +kernel
private theorem plateStats_75_40 : tailPlate 75 40 = (1482, 73853) := by decide +kernel
theorem groupStats_243_75_40 : statsWU 243 75 40 = (306033, 42738163, 14884714, 7093617947) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)
theorem groupStats_257_75_40 : statsWU 257 75 40 = (326781, 47935537, 15918656, 8395897289) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)
theorem groupStats_258_75_40 : statsWU 258 75 40 = (328263, 48317893, 15992509, 8494545137) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_75_40
theorem groupStats_259_75_40 : statsWU 259 75 40 = (329745, 48701731, 16066362, 8593959179) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_75_40
theorem groupStats_260_75_40 : statsWU 260 75 40 = (331227, 49087051, 16140215, 8694142379) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_75_40
theorem groupStats_261_75_40 : statsWU 261 75 40 = (332709, 49473853, 16214068, 8795097701) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_75_40
theorem groupStats_262_75_40 : statsWU 262 75 40 = (334191, 49862137, 16287921, 8896828109) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)
theorem groupStats_263_75_40 : statsWU 263 75 40 = (335673, 50251903, 16361774, 8999336567) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)
theorem groupStats_264_75_40 : statsWU 264 75 40 = (337155, 50643151, 16435627, 9102626039) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)
theorem groupStats_265_75_40 : statsWU 265 75 40 = (338637, 51035881, 16509480, 9206699489) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)
theorem groupStats_266_75_40 : statsWU 266 75 40 = (340119, 51430093, 16583333, 9311559881) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)
theorem groupStats_267_75_40 : statsWU 267 75 40 = (341601, 51825787, 16657186, 9417210179) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)
theorem groupStats_268_75_40 : statsWU 268 75 40 = (343083, 52222963, 16731039, 9523653347) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)
theorem groupStats_269_75_40 : statsWU 269 75 40 = (344565, 52621621, 16804892, 9630892349) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)
theorem groupStats_270_75_40 : statsWU 270 75 40 = (346047, 53021761, 16878745, 9738930149) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)
theorem groupStats_271_75_40 : statsWU 271 75 40 = (347529, 53423383, 16952598, 9847769711) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)
theorem groupStats_272_75_40 : statsWU 272 75 40 = (349011, 53826487, 17026451, 9957413999) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)
theorem groupStats_273_75_40 : statsWU 273 75 40 = (350493, 54231073, 17100304, 10067865977) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)

def baseRank_75_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData418
def tailRank_75_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData134
theorem rank_eq_75_41 : buildWUTables 75 41 = (baseRank_75_41, tailRank_75_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_75_41
private theorem baseStats_75_41 : tailBase 75 41 = (55575, 2915341, 2403557, 165699209) := by decide +kernel
private theorem plateStats_75_41 : tailPlate 75 41 = (1482, 73853) := by decide +kernel
theorem groupStats_243_75_41 : statsWU 243 75 41 = (306033, 42738163, 14884714, 7093617947) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)
theorem groupStats_257_75_41 : statsWU 257 75 41 = (326781, 47935537, 15918656, 8395897289) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)
theorem groupStats_258_75_41 : statsWU 258 75 41 = (328263, 48317893, 15992509, 8494545137) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_75_41
theorem groupStats_259_75_41 : statsWU 259 75 41 = (329745, 48701731, 16066362, 8593959179) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_75_41
theorem groupStats_260_75_41 : statsWU 260 75 41 = (331227, 49087051, 16140215, 8694142379) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_75_41
theorem groupStats_261_75_41 : statsWU 261 75 41 = (332709, 49473853, 16214068, 8795097701) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_75_41
theorem groupStats_262_75_41 : statsWU 262 75 41 = (334191, 49862137, 16287921, 8896828109) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)
theorem groupStats_263_75_41 : statsWU 263 75 41 = (335673, 50251903, 16361774, 8999336567) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)
theorem groupStats_264_75_41 : statsWU 264 75 41 = (337155, 50643151, 16435627, 9102626039) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)
theorem groupStats_265_75_41 : statsWU 265 75 41 = (338637, 51035881, 16509480, 9206699489) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)
theorem groupStats_266_75_41 : statsWU 266 75 41 = (340119, 51430093, 16583333, 9311559881) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)
theorem groupStats_267_75_41 : statsWU 267 75 41 = (341601, 51825787, 16657186, 9417210179) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)
theorem groupStats_268_75_41 : statsWU 268 75 41 = (343083, 52222963, 16731039, 9523653347) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)
theorem groupStats_269_75_41 : statsWU 269 75 41 = (344565, 52621621, 16804892, 9630892349) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)
theorem groupStats_270_75_41 : statsWU 270 75 41 = (346047, 53021761, 16878745, 9738930149) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)
theorem groupStats_271_75_41 : statsWU 271 75 41 = (347529, 53423383, 16952598, 9847769711) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)
theorem groupStats_272_75_41 : statsWU 272 75 41 = (349011, 53826487, 17026451, 9957413999) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)
theorem groupStats_273_75_41 : statsWU 273 75 41 = (350493, 54231073, 17100304, 10067865977) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)

def baseRank_75_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData418
def tailRank_75_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData134
theorem rank_eq_75_42 : buildWUTables 75 42 = (baseRank_75_42, tailRank_75_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_75_42
private theorem baseStats_75_42 : tailBase 75 42 = (55575, 2915341, 2403557, 165699209) := by decide +kernel
private theorem plateStats_75_42 : tailPlate 75 42 = (1482, 73853) := by decide +kernel
theorem groupStats_243_75_42 : statsWU 243 75 42 = (306033, 42738163, 14884714, 7093617947) :=
  statsWU_of_cached (by decide) baseStats_75_42 plateStats_75_42 (by decide +kernel)
theorem groupStats_257_75_42 : statsWU 257 75 42 = (326781, 47935537, 15918656, 8395897289) :=
  statsWU_of_cached (by decide) baseStats_75_42 plateStats_75_42 (by decide +kernel)
theorem groupStats_258_75_42 : statsWU 258 75 42 = (328263, 48317893, 15992509, 8494545137) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_75_42
theorem groupStats_259_75_42 : statsWU 259 75 42 = (329745, 48701731, 16066362, 8593959179) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_75_42
theorem groupStats_260_75_42 : statsWU 260 75 42 = (331227, 49087051, 16140215, 8694142379) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_75_42
theorem groupStats_261_75_42 : statsWU 261 75 42 = (332709, 49473853, 16214068, 8795097701) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_75_42
theorem groupStats_262_75_42 : statsWU 262 75 42 = (334191, 49862137, 16287921, 8896828109) :=
  statsWU_of_cached (by decide) baseStats_75_42 plateStats_75_42 (by decide +kernel)
theorem groupStats_263_75_42 : statsWU 263 75 42 = (335673, 50251903, 16361774, 8999336567) :=
  statsWU_of_cached (by decide) baseStats_75_42 plateStats_75_42 (by decide +kernel)
theorem groupStats_264_75_42 : statsWU 264 75 42 = (337155, 50643151, 16435627, 9102626039) :=
  statsWU_of_cached (by decide) baseStats_75_42 plateStats_75_42 (by decide +kernel)
theorem groupStats_265_75_42 : statsWU 265 75 42 = (338637, 51035881, 16509480, 9206699489) :=
  statsWU_of_cached (by decide) baseStats_75_42 plateStats_75_42 (by decide +kernel)
theorem groupStats_266_75_42 : statsWU 266 75 42 = (340119, 51430093, 16583333, 9311559881) :=
  statsWU_of_cached (by decide) baseStats_75_42 plateStats_75_42 (by decide +kernel)
theorem groupStats_267_75_42 : statsWU 267 75 42 = (341601, 51825787, 16657186, 9417210179) :=
  statsWU_of_cached (by decide) baseStats_75_42 plateStats_75_42 (by decide +kernel)
theorem groupStats_268_75_42 : statsWU 268 75 42 = (343083, 52222963, 16731039, 9523653347) :=
  statsWU_of_cached (by decide) baseStats_75_42 plateStats_75_42 (by decide +kernel)
theorem groupStats_269_75_42 : statsWU 269 75 42 = (344565, 52621621, 16804892, 9630892349) :=
  statsWU_of_cached (by decide) baseStats_75_42 plateStats_75_42 (by decide +kernel)
theorem groupStats_270_75_42 : statsWU 270 75 42 = (346047, 53021761, 16878745, 9738930149) :=
  statsWU_of_cached (by decide) baseStats_75_42 plateStats_75_42 (by decide +kernel)
theorem groupStats_271_75_42 : statsWU 271 75 42 = (347529, 53423383, 16952598, 9847769711) :=
  statsWU_of_cached (by decide) baseStats_75_42 plateStats_75_42 (by decide +kernel)
theorem groupStats_272_75_42 : statsWU 272 75 42 = (349011, 53826487, 17026451, 9957413999) :=
  statsWU_of_cached (by decide) baseStats_75_42 plateStats_75_42 (by decide +kernel)

def baseRank_76_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData419
def tailRank_76_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData114
theorem rank_eq_76_34 : buildWUTables 76 34 = (baseRank_76_34, tailRank_76_34) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_76_34
private theorem baseStats_76_34 : tailBase 76 34 = (57190, 3038595, 2488850, 174993875) := by decide +kernel
private theorem plateStats_76_34 : tailPlate 76 34 = (1505, 75635) := by decide +kernel
theorem groupStats_198_76_34 : statsWU 198 76 34 = (242305, 28399350, 11791955, 3882785620) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)
theorem groupStats_201_76_34 : statsWU 201 76 34 = (246820, 29302350, 12018860, 4063388630) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)
theorem groupStats_202_76_34 : statsWU 202 76 34 = (248325, 29606360, 12094495, 4124798650) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)
theorem groupStats_208_76_34 : statsWU 208 76 34 = (257355, 31462025, 12548305, 4506164145) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)
theorem groupStats_209_76_34 : statsWU 209 76 34 = (258860, 31776570, 12623940, 4571904050) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)
theorem groupStats_244_76_34 : statsWU 244 76 34 = (311535, 43733795, 15271165, 7291566975) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_244_76_34
theorem groupStats_245_76_34 : statsWU 245 76 34 = (313040, 44102520, 15346800, 7381904600) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)
theorem groupStats_246_76_34 : statsWU 246 76 34 = (314545, 44472750, 15422435, 7472981180) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)
theorem groupStats_247_76_34 : statsWU 247 76 34 = (316050, 44844485, 15498070, 7564799725) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)
theorem groupStats_248_76_34 : statsWU 248 76 34 = (317555, 45217725, 15573705, 7657363245) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)
theorem groupStats_249_76_34 : statsWU 249 76 34 = (319060, 45592470, 15649340, 7750674750) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)
theorem groupStats_250_76_34 : statsWU 250 76 34 = (320565, 45968720, 15724975, 7844737250) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)
theorem groupStats_251_76_34 : statsWU 251 76 34 = (322070, 46346475, 15800610, 7939553755) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)
theorem groupStats_252_76_34 : statsWU 252 76 34 = (323575, 46725735, 15876245, 8035127275) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)
theorem groupStats_253_76_34 : statsWU 253 76 34 = (325080, 47106500, 15951880, 8131460820) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)
theorem groupStats_254_76_34 : statsWU 254 76 34 = (326585, 47488770, 16027515, 8228557400) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)
theorem groupStats_255_76_34 : statsWU 255 76 34 = (328090, 47872545, 16103150, 8326420025) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)

def baseRank_76_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData420
def tailRank_76_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData121
theorem rank_eq_76_35 : buildWUTables 76 35 = (baseRank_76_35, tailRank_76_35) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_76_35
private theorem baseStats_76_35 : tailBase 76 35 = (57456, 3053610, 2508240, 175873950) := by decide +kernel
private theorem plateStats_76_35 : tailPlate 76 35 = (1512, 76146) := by decide +kernel
theorem groupStats_202_76_35 : statsWU 202 76 35 = (249480, 29744946, 12178782, 4144049910) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_204_76_35 : statsWU 204 76 35 = (252504, 30360330, 12331074, 4269281310) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_206_76_35 : statsWU 206 76 35 = (255528, 30981762, 12483366, 4396986342) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_207_76_35 : statsWU 207 76 35 = (257040, 31294746, 12559512, 4461774030) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_208_76_35 : statsWU 208 76 35 = (258552, 31609242, 12635658, 4527189198) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_209_76_35 : statsWU 209 76 35 = (260064, 31925250, 12711804, 4593234870) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_211_76_35 : statsWU 211 76 35 = (263088, 32561802, 12864096, 4727229822) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_213_76_35 : statsWU 213 76 35 = (266112, 33204402, 13016388, 4863783078) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_243_76_35 : statsWU 243 76 35 = (311472, 43569162, 15300768, 7235528958) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_243_76_35
theorem groupStats_244_76_35 : statsWU 244 76 35 = (312984, 43938090, 15376914, 7325547390) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_245_76_35 : statsWU 245 76 35 = (314496, 44308530, 15453060, 7416305190) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_246_76_35 : statsWU 246 76 35 = (316008, 44680482, 15529206, 7507805382) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_247_76_35 : statsWU 247 76 35 = (317520, 45053946, 15605352, 7600050990) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_248_76_35 : statsWU 248 76 35 = (319032, 45428922, 15681498, 7693045038) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_249_76_35 : statsWU 249 76 35 = (320544, 45805410, 15757644, 7786790550) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_250_76_35 : statsWU 250 76 35 = (322056, 46183410, 15833790, 7881290550) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_251_76_35 : statsWU 251 76 35 = (323568, 46562922, 15909936, 7976548062) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_252_76_35 : statsWU 252 76 35 = (325080, 46943946, 15986082, 8072566110) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece10

section BundlePiece11

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q11 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_76_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData421
def tailRank_76_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData128
theorem rank_eq_76_36 : buildWUTables 76 36 = (baseRank_76_36, tailRank_76_36) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_76_36
private theorem baseStats_76_36 : tailBase 76 36 = (57646, 3064340, 2522290, 176502950) := by decide +kernel
private theorem plateStats_76_36 : tailPlate 76 36 = (1517, 76516) := by decide +kernel
theorem groupStats_201_76_36 : statsWU 201 76 36 = (248788, 29537507, 12163306, 4095901517) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_203_76_36 : statsWU 203 76 36 = (251822, 30151892, 12316338, 4220315238) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_205_76_36 : statsWU 205 76 36 = (254856, 30772345, 12469370, 4347198635) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_206_76_36 : statsWU 206 76 36 = (256373, 31084847, 12545886, 4411574047) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_207_76_36 : statsWU 207 76 36 = (257890, 31398866, 12622402, 4476575980) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_208_76_36 : statsWU 208 76 36 = (259407, 31714402, 12698918, 4542207468) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_209_76_36 : statsWU 209 76 36 = (260924, 32031455, 12775434, 4608471545) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_210_76_36 : statsWU 210 76 36 = (262441, 32350025, 12851950, 4675371245) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_211_76_36 : statsWU 211 76 36 = (263958, 32670112, 12928466, 4742909602) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_213_76_36 : statsWU 213 76 36 = (266992, 33314837, 13081498, 4879914423) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_243_76_36 : statsWU 243 76 36 = (312502, 43713872, 15376978, 7259503378) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_245_76_36 : statsWU 245 76 36 = (315536, 44455685, 15530010, 7440877415) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_246_76_36 : statsWU 246 76 36 = (317053, 44828867, 15606526, 7532680187) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_247_76_36 : statsWU 247 76 36 = (318570, 45203566, 15683042, 7625230840) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_248_76_36 : statsWU 248 76 36 = (320087, 45579782, 15759558, 7718532408) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_249_76_36 : statsWU 249 76 36 = (321604, 45957515, 15836074, 7812587925) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_250_76_36 : statsWU 250 76 36 = (323121, 46336765, 15912590, 7907400425) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_251_76_36 : statsWU 251 76 36 = (324638, 46717532, 15989106, 8002972942) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_252_76_36 : statsWU 252 76 36 = (326155, 47099816, 16065622, 8099308510) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)

def baseRank_76_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData422
def tailRank_76_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData135
theorem rank_eq_76_37 : buildWUTables 76 37 = (baseRank_76_37, tailRank_76_37) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_76_37
private theorem baseStats_76_37 : tailBase 76 37 = (57760, 3070780, 2530838, 176880500) := by decide +kernel
private theorem plateStats_76_37 : tailPlate 76 37 = (1520, 76741) := by decide +kernel
theorem groupStats_201_76_37 : statsWU 201 76 37 = (249280, 29596300, 12200204, 4104030020) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_203_76_37 : statsWU 203 76 37 = (252320, 30211900, 12353686, 4228689780) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_204_76_37 : statsWU 204 76 37 = (253840, 30521980, 12430427, 4291946100) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_205_76_37 : statsWU 205 76 37 = (255360, 30833580, 12507168, 4355824100) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_206_76_37 : statsWU 206 76 37 = (256880, 31146700, 12583909, 4420326820) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_207_76_37 : statsWU 207 76 37 = (258400, 31461340, 12660650, 4485457300) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_208_76_37 : statsWU 208 76 37 = (259920, 31777500, 12737391, 4551218580) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_209_76_37 : statsWU 209 76 37 = (261440, 32095180, 12814132, 4617613700) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_210_76_37 : statsWU 210 76 37 = (262960, 32414380, 12890873, 4684645700) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_211_76_37 : statsWU 211 76 37 = (264480, 32735100, 12967614, 4752317620) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_243_76_37 : statsWU 243 76 37 = (313120, 43800700, 15423326, 7273888180) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_244_76_37 : statsWU 244 76 37 = (314640, 44171580, 15500067, 7364382900) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_245_76_37 : statsWU 245 76 37 = (316160, 44543980, 15576808, 7455620900) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_246_76_37 : statsWU 246 76 37 = (317680, 44917900, 15653549, 7547605220) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_247_76_37 : statsWU 247 76 37 = (319200, 45293340, 15730290, 7640338900) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_248_76_37 : statsWU 248 76 37 = (320720, 45670300, 15807031, 7733824980) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_249_76_37 : statsWU 249 76 37 = (322240, 46048780, 15883772, 7828066500) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_250_76_37 : statsWU 250 76 37 = (323760, 46428780, 15960513, 7923066500) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_251_76_37 : statsWU 251 76 37 = (325280, 46810300, 16037254, 8018828020) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_252_76_37 : statsWU 252 76 37 = (326800, 47193340, 16113995, 8115354100) :=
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
theorem groupStats_259_76_37 : statsWU 259 76 37 = (337440, 49917180, 16651182, 8812699700) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_260_76_37 : statsWU 260 76 37 = (338960, 50312380, 16727923, 8915451700) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_261_76_37 : statsWU 261 76 37 = (340480, 50709100, 16804664, 9018995620) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_262_76_37 : statsWU 262 76 37 = (342000, 51107340, 16881405, 9123334500) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_263_76_37 : statsWU 263 76 37 = (343520, 51507100, 16958146, 9228471380) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_265_76_37 : statsWU 265 76 37 = (346560, 52311180, 17111628, 9441151300) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_266_76_37 : statsWU 266 76 37 = (348080, 52715500, 17188369, 9548700420) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_267_76_37 : statsWU 267 76 37 = (349600, 53121340, 17265110, 9657059700) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_268_76_37 : statsWU 268 76 37 = (351120, 53528700, 17341851, 9766232180) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_269_76_37 : statsWU 269 76 37 = (352640, 53937580, 17418592, 9876220900) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_270_76_37 : statsWU 270 76 37 = (354160, 54347980, 17495333, 9987028900) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_271_76_37 : statsWU 271 76 37 = (355680, 54759900, 17572074, 10098659220) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_272_76_37 : statsWU 272 76 37 = (357200, 55173340, 17648815, 10211114900) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_273_76_37 : statsWU 273 76 37 = (358720, 55588300, 17725556, 10324398980) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_274_76_37 : statsWU 274 76 37 = (360240, 56004780, 17802297, 10438514500) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_275_76_37 : statsWU 275 76 37 = (361760, 56422780, 17879038, 10553464500) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_276_76_37 : statsWU 276 76 37 = (363280, 56842300, 17955779, 10669252020) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_277_76_37 : statsWU 277 76 37 = (364800, 57263340, 18032520, 10785880100) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_278_76_37 : statsWU 278 76 37 = (366320, 57685900, 18109261, 10903351780) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)

def baseRank_76_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData423
def tailRank_76_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData143
theorem rank_eq_76_38 : buildWUTables 76 38 = (baseRank_76_38, tailRank_76_38) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_76_38
private theorem baseStats_76_38 : tailBase 76 38 = (57798, 3072927, 2533726, 177006375) := by decide +kernel
private theorem plateStats_76_38 : tailPlate 76 38 = (1521, 76817) := by decide +kernel
theorem groupStats_237_76_38 : statsWU 237 76 38 = (304200, 41634840, 14978080, 6750806400) :=
  statsWU_of_cached (by decide) baseStats_76_38 plateStats_76_38 (by decide +kernel)
theorem groupStats_252_76_38 : statsWU 252 76 38 = (327015, 47224515, 16130335, 8120702655) :=
  statsWU_of_cached (by decide) baseStats_76_38 plateStats_76_38 (by decide +kernel)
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
theorem groupStats_258_76_38 : statsWU 258 76 38 = (336141, 49556208, 16591237, 8716476834) :=
  statsWU_of_cached (by decide) baseStats_76_38 plateStats_76_38 (by decide +kernel)
theorem groupStats_259_76_38 : statsWU 259 76 38 = (337662, 49950147, 16668054, 8818507035) :=
  statsWU_of_cached (by decide) baseStats_76_38 plateStats_76_38 (by decide +kernel)
theorem groupStats_260_76_38 : statsWU 260 76 38 = (339183, 50345607, 16744871, 8921326635) :=
  statsWU_of_cached (by decide) baseStats_76_38 plateStats_76_38 (by decide +kernel)
theorem groupStats_261_76_38 : statsWU 261 76 38 = (340704, 50742588, 16821688, 9024938676) :=
  statsWU_of_cached (by decide) baseStats_76_38 plateStats_76_38 (by decide +kernel)
theorem groupStats_262_76_38 : statsWU 262 76 38 = (342225, 51141090, 16898505, 9129346200) :=
  statsWU_of_cached (by decide) baseStats_76_38 plateStats_76_38 (by decide +kernel)
theorem groupStats_266_76_38 : statsWU 266 76 38 = (348309, 52750308, 17205773, 9554991966) :=
  statsWU_of_cached (by decide) baseStats_76_38 plateStats_76_38 (by decide +kernel)
theorem groupStats_267_76_38 : statsWU 267 76 38 = (349830, 53156415, 17282590, 9663422535) :=
  statsWU_of_cached (by decide) baseStats_76_38 plateStats_76_38 (by decide +kernel)
theorem groupStats_268_76_38 : statsWU 268 76 38 = (351351, 53564043, 17359407, 9772666839) :=
  statsWU_of_cached (by decide) baseStats_76_38 plateStats_76_38 (by decide +kernel)
theorem groupStats_269_76_38 : statsWU 269 76 38 = (352872, 53973192, 17436224, 9882727920) :=
  statsWU_of_cached (by decide) baseStats_76_38 plateStats_76_38 (by decide +kernel)
theorem groupStats_270_76_38 : statsWU 270 76 38 = (354393, 54383862, 17513041, 9993608820) :=
  statsWU_of_cached (by decide) baseStats_76_38 plateStats_76_38 (by decide +kernel)
theorem groupStats_271_76_38 : statsWU 271 76 38 = (355914, 54796053, 17589858, 10105312581) :=
  statsWU_of_cached (by decide) baseStats_76_38 plateStats_76_38 (by decide +kernel)
theorem groupStats_272_76_38 : statsWU 272 76 38 = (357435, 55209765, 17666675, 10217842245) :=
  statsWU_of_cached (by decide) baseStats_76_38 plateStats_76_38 (by decide +kernel)
theorem groupStats_273_76_38 : statsWU 273 76 38 = (358956, 55624998, 17743492, 10331200854) :=
  statsWU_of_cached (by decide) baseStats_76_38 plateStats_76_38 (by decide +kernel)
theorem groupStats_274_76_38 : statsWU 274 76 38 = (360477, 56041752, 17820309, 10445391450) :=
  statsWU_of_cached (by decide) baseStats_76_38 plateStats_76_38 (by decide +kernel)
theorem groupStats_275_76_38 : statsWU 275 76 38 = (361998, 56460027, 17897126, 10560417075) :=
  statsWU_of_cached (by decide) baseStats_76_38 plateStats_76_38 (by decide +kernel)
theorem groupStats_276_76_38 : statsWU 276 76 38 = (363519, 56879823, 17973943, 10676280771) :=
  statsWU_of_cached (by decide) baseStats_76_38 plateStats_76_38 (by decide +kernel)
theorem groupStats_277_76_38 : statsWU 277 76 38 = (365040, 57301140, 18050760, 10792985580) :=
  statsWU_of_cached (by decide) baseStats_76_38 plateStats_76_38 (by decide +kernel)

def baseRank_76_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData423
def tailRank_76_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData143
theorem rank_eq_76_39 : buildWUTables 76 39 = (baseRank_76_39, tailRank_76_39) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_76_39
private theorem baseStats_76_39 : tailBase 76 39 = (57798, 3072927, 2533726, 177006375) := by decide +kernel
private theorem plateStats_76_39 : tailPlate 76 39 = (1521, 76817) := by decide +kernel
theorem groupStats_237_76_39 : statsWU 237 76 39 = (304200, 41634840, 14978080, 6750806400) :=
  statsWU_of_cached (by decide) baseStats_76_39 plateStats_76_39 (by decide +kernel)
theorem groupStats_251_76_39 : statsWU 251 76 39 = (325494, 46841223, 16053518, 8024113071) :=
  statsWU_of_cached (by decide) baseStats_76_39 plateStats_76_39 (by decide +kernel)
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
theorem groupStats_258_76_39 : statsWU 258 76 39 = (336141, 49556208, 16591237, 8716476834) :=
  statsWU_of_cached (by decide) baseStats_76_39 plateStats_76_39 (by decide +kernel)
theorem groupStats_259_76_39 : statsWU 259 76 39 = (337662, 49950147, 16668054, 8818507035) :=
  statsWU_of_cached (by decide) baseStats_76_39 plateStats_76_39 (by decide +kernel)
theorem groupStats_260_76_39 : statsWU 260 76 39 = (339183, 50345607, 16744871, 8921326635) :=
  statsWU_of_cached (by decide) baseStats_76_39 plateStats_76_39 (by decide +kernel)
theorem groupStats_261_76_39 : statsWU 261 76 39 = (340704, 50742588, 16821688, 9024938676) :=
  statsWU_of_cached (by decide) baseStats_76_39 plateStats_76_39 (by decide +kernel)
theorem groupStats_262_76_39 : statsWU 262 76 39 = (342225, 51141090, 16898505, 9129346200) :=
  statsWU_of_cached (by decide) baseStats_76_39 plateStats_76_39 (by decide +kernel)
theorem groupStats_266_76_39 : statsWU 266 76 39 = (348309, 52750308, 17205773, 9554991966) :=
  statsWU_of_cached (by decide) baseStats_76_39 plateStats_76_39 (by decide +kernel)
theorem groupStats_267_76_39 : statsWU 267 76 39 = (349830, 53156415, 17282590, 9663422535) :=
  statsWU_of_cached (by decide) baseStats_76_39 plateStats_76_39 (by decide +kernel)
theorem groupStats_268_76_39 : statsWU 268 76 39 = (351351, 53564043, 17359407, 9772666839) :=
  statsWU_of_cached (by decide) baseStats_76_39 plateStats_76_39 (by decide +kernel)
theorem groupStats_269_76_39 : statsWU 269 76 39 = (352872, 53973192, 17436224, 9882727920) :=
  statsWU_of_cached (by decide) baseStats_76_39 plateStats_76_39 (by decide +kernel)
theorem groupStats_270_76_39 : statsWU 270 76 39 = (354393, 54383862, 17513041, 9993608820) :=
  statsWU_of_cached (by decide) baseStats_76_39 plateStats_76_39 (by decide +kernel)
theorem groupStats_271_76_39 : statsWU 271 76 39 = (355914, 54796053, 17589858, 10105312581) :=
  statsWU_of_cached (by decide) baseStats_76_39 plateStats_76_39 (by decide +kernel)
theorem groupStats_272_76_39 : statsWU 272 76 39 = (357435, 55209765, 17666675, 10217842245) :=
  statsWU_of_cached (by decide) baseStats_76_39 plateStats_76_39 (by decide +kernel)
theorem groupStats_273_76_39 : statsWU 273 76 39 = (358956, 55624998, 17743492, 10331200854) :=
  statsWU_of_cached (by decide) baseStats_76_39 plateStats_76_39 (by decide +kernel)
theorem groupStats_274_76_39 : statsWU 274 76 39 = (360477, 56041752, 17820309, 10445391450) :=
  statsWU_of_cached (by decide) baseStats_76_39 plateStats_76_39 (by decide +kernel)
theorem groupStats_275_76_39 : statsWU 275 76 39 = (361998, 56460027, 17897126, 10560417075) :=
  statsWU_of_cached (by decide) baseStats_76_39 plateStats_76_39 (by decide +kernel)
theorem groupStats_276_76_39 : statsWU 276 76 39 = (363519, 56879823, 17973943, 10676280771) :=
  statsWU_of_cached (by decide) baseStats_76_39 plateStats_76_39 (by decide +kernel)

def baseRank_76_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData423
def tailRank_76_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData143
theorem rank_eq_76_40 : buildWUTables 76 40 = (baseRank_76_40, tailRank_76_40) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_76_40
private theorem baseStats_76_40 : tailBase 76 40 = (57798, 3072927, 2533726, 177006375) := by decide +kernel
private theorem plateStats_76_40 : tailPlate 76 40 = (1521, 76817) := by decide +kernel
theorem groupStats_237_76_40 : statsWU 237 76 40 = (304200, 41634840, 14978080, 6750806400) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_251_76_40 : statsWU 251 76 40 = (325494, 46841223, 16053518, 8024113071) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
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
theorem groupStats_257_76_40 : statsWU 257 76 40 = (334620, 49163790, 16514420, 8615232990) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_76_40
theorem groupStats_258_76_40 : statsWU 258 76 40 = (336141, 49556208, 16591237, 8716476834) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_259_76_40 : statsWU 259 76 40 = (337662, 49950147, 16668054, 8818507035) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_260_76_40 : statsWU 260 76 40 = (339183, 50345607, 16744871, 8921326635) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_261_76_40 : statsWU 261 76 40 = (340704, 50742588, 16821688, 9024938676) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_266_76_40 : statsWU 266 76 40 = (348309, 52750308, 17205773, 9554991966) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_267_76_40 : statsWU 267 76 40 = (349830, 53156415, 17282590, 9663422535) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_76_40
theorem groupStats_268_76_40 : statsWU 268 76 40 = (351351, 53564043, 17359407, 9772666839) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_269_76_40 : statsWU 269 76 40 = (352872, 53973192, 17436224, 9882727920) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_270_76_40 : statsWU 270 76 40 = (354393, 54383862, 17513041, 9993608820) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_271_76_40 : statsWU 271 76 40 = (355914, 54796053, 17589858, 10105312581) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_272_76_40 : statsWU 272 76 40 = (357435, 55209765, 17666675, 10217842245) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_273_76_40 : statsWU 273 76 40 = (358956, 55624998, 17743492, 10331200854) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_274_76_40 : statsWU 274 76 40 = (360477, 56041752, 17820309, 10445391450) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_275_76_40 : statsWU 275 76 40 = (361998, 56460027, 17897126, 10560417075) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece11

section BundlePiece12

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q12 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_76_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData423
def tailRank_76_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData143
theorem rank_eq_76_41 : buildWUTables 76 41 = (baseRank_76_41, tailRank_76_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_76_41
private theorem baseStats_76_41 : tailBase 76 41 = (57798, 3072927, 2533726, 177006375) := by decide +kernel
private theorem plateStats_76_41 : tailPlate 76 41 = (1521, 76817) := by decide +kernel
theorem groupStats_237_76_41 : statsWU 237 76 41 = (304200, 41634840, 14978080, 6750806400) :=
  statsWU_of_cached (by decide) baseStats_76_41 plateStats_76_41 (by decide +kernel)
theorem groupStats_251_76_41 : statsWU 251 76 41 = (325494, 46841223, 16053518, 8024113071) :=
  statsWU_of_cached (by decide) baseStats_76_41 plateStats_76_41 (by decide +kernel)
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
theorem groupStats_257_76_41 : statsWU 257 76 41 = (334620, 49163790, 16514420, 8615232990) :=
  statsWU_of_cached (by decide) baseStats_76_41 plateStats_76_41 (by decide +kernel)
theorem groupStats_258_76_41 : statsWU 258 76 41 = (336141, 49556208, 16591237, 8716476834) :=
  statsWU_of_cached (by decide) baseStats_76_41 plateStats_76_41 (by decide +kernel)
theorem groupStats_259_76_41 : statsWU 259 76 41 = (337662, 49950147, 16668054, 8818507035) :=
  statsWU_of_cached (by decide) baseStats_76_41 plateStats_76_41 (by decide +kernel)
theorem groupStats_260_76_41 : statsWU 260 76 41 = (339183, 50345607, 16744871, 8921326635) :=
  statsWU_of_cached (by decide) baseStats_76_41 plateStats_76_41 (by decide +kernel)
theorem groupStats_261_76_41 : statsWU 261 76 41 = (340704, 50742588, 16821688, 9024938676) :=
  statsWU_of_cached (by decide) baseStats_76_41 plateStats_76_41 (by decide +kernel)
theorem groupStats_266_76_41 : statsWU 266 76 41 = (348309, 52750308, 17205773, 9554991966) :=
  statsWU_of_cached (by decide) baseStats_76_41 plateStats_76_41 (by decide +kernel)
theorem groupStats_267_76_41 : statsWU 267 76 41 = (349830, 53156415, 17282590, 9663422535) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_76_41
theorem groupStats_268_76_41 : statsWU 268 76 41 = (351351, 53564043, 17359407, 9772666839) :=
  statsWU_of_cached (by decide) baseStats_76_41 plateStats_76_41 (by decide +kernel)
theorem groupStats_269_76_41 : statsWU 269 76 41 = (352872, 53973192, 17436224, 9882727920) :=
  statsWU_of_cached (by decide) baseStats_76_41 plateStats_76_41 (by decide +kernel)
theorem groupStats_270_76_41 : statsWU 270 76 41 = (354393, 54383862, 17513041, 9993608820) :=
  statsWU_of_cached (by decide) baseStats_76_41 plateStats_76_41 (by decide +kernel)
theorem groupStats_271_76_41 : statsWU 271 76 41 = (355914, 54796053, 17589858, 10105312581) :=
  statsWU_of_cached (by decide) baseStats_76_41 plateStats_76_41 (by decide +kernel)
theorem groupStats_272_76_41 : statsWU 272 76 41 = (357435, 55209765, 17666675, 10217842245) :=
  statsWU_of_cached (by decide) baseStats_76_41 plateStats_76_41 (by decide +kernel)
theorem groupStats_273_76_41 : statsWU 273 76 41 = (358956, 55624998, 17743492, 10331200854) :=
  statsWU_of_cached (by decide) baseStats_76_41 plateStats_76_41 (by decide +kernel)
theorem groupStats_274_76_41 : statsWU 274 76 41 = (360477, 56041752, 17820309, 10445391450) :=
  statsWU_of_cached (by decide) baseStats_76_41 plateStats_76_41 (by decide +kernel)

def baseRank_76_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData423
def tailRank_76_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData143
theorem rank_eq_76_42 : buildWUTables 76 42 = (baseRank_76_42, tailRank_76_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_76_42
private theorem baseStats_76_42 : tailBase 76 42 = (57798, 3072927, 2533726, 177006375) := by decide +kernel
private theorem plateStats_76_42 : tailPlate 76 42 = (1521, 76817) := by decide +kernel
theorem groupStats_237_76_42 : statsWU 237 76 42 = (304200, 41634840, 14978080, 6750806400) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_251_76_42 : statsWU 251 76 42 = (325494, 46841223, 16053518, 8024113071) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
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
theorem groupStats_257_76_42 : statsWU 257 76 42 = (334620, 49163790, 16514420, 8615232990) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_258_76_42 : statsWU 258 76 42 = (336141, 49556208, 16591237, 8716476834) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_259_76_42 : statsWU 259 76 42 = (337662, 49950147, 16668054, 8818507035) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_260_76_42 : statsWU 260 76 42 = (339183, 50345607, 16744871, 8921326635) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_261_76_42 : statsWU 261 76 42 = (340704, 50742588, 16821688, 9024938676) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_266_76_42 : statsWU 266 76 42 = (348309, 52750308, 17205773, 9554991966) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_267_76_42 : statsWU 267 76 42 = (349830, 53156415, 17282590, 9663422535) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_76_42
theorem groupStats_268_76_42 : statsWU 268 76 42 = (351351, 53564043, 17359407, 9772666839) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_269_76_42 : statsWU 269 76 42 = (352872, 53973192, 17436224, 9882727920) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_270_76_42 : statsWU 270 76 42 = (354393, 54383862, 17513041, 9993608820) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_271_76_42 : statsWU 271 76 42 = (355914, 54796053, 17589858, 10105312581) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_272_76_42 : statsWU 272 76 42 = (357435, 55209765, 17666675, 10217842245) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_273_76_42 : statsWU 273 76 42 = (358956, 55624998, 17743492, 10331200854) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)

def baseRank_77_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData424
def tailRank_77_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData122
theorem rank_eq_77_35 : buildWUTables 77 35 = (baseRank_77_35, tailRank_77_35) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_77_35
private theorem baseStats_77_35 : tailBase 77 35 = (59598, 3209262, 2632896, 187285812) := by decide +kernel
private theorem plateStats_77_35 : tailPlate 77 35 = (1548, 78918) := by decide +kernel
theorem groupStats_200_77_35 : statsWU 200 77 35 = (251550, 29794614, 12418728, 4115295564) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_201_77_35 : statsWU 201 77 35 = (253098, 30105762, 12497646, 4177836312) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_203_77_35 : statsWU 203 77 35 = (256194, 30732702, 12655482, 4304792436) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_203_77_35
theorem groupStats_204_77_35 : statsWU 204 77 35 = (257742, 31048494, 12734400, 4369214004) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_205_77_35 : statsWU 205 77 35 = (259290, 31365834, 12813318, 4434268704) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_207_77_35 : statsWU 207 77 35 = (262386, 32005158, 12971154, 4566289884) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_208_77_35 : statsWU 208 77 35 = (263934, 32327142, 13050072, 4633262556) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_210_77_35 : statsWU 210 77 35 = (267030, 32975754, 13207908, 4769147544) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_212_77_35 : statsWU 212 77 35 = (270126, 33630558, 13365744, 4907639364) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_242_77_35 : statsWU 242 77 35 = (316566, 44195658, 15733284, 7314678744) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_242_77_35
theorem groupStats_243_77_35 : statsWU 243 77 35 = (318114, 44571822, 15812202, 7406086596) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_244_77_35 : statsWU 244 77 35 = (319662, 44949534, 15891120, 7498248324) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_245_77_35 : statsWU 245 77 35 = (321210, 45328794, 15970038, 7591167024) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_247_77_35 : statsWU 247 77 35 = (324306, 46091958, 16127874, 7779287724) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_249_77_35 : statsWU 249 77 35 = (327402, 46861314, 16285710, 7970473464) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_252_77_35 : statsWU 252 77 35 = (332046, 48026958, 16522464, 8263053204) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_252_77_35
theorem groupStats_253_77_35 : statsWU 253 77 35 = (333594, 48418602, 16601382, 8362139136) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)

def baseRank_77_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData425
def tailRank_77_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData129
theorem rank_eq_77_36 : buildWUTables 77 36 = (baseRank_77_36, tailRank_77_36) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_77_36
private theorem baseStats_77_36 : tailBase 77 36 = (59829, 3222478, 2650088, 188070778) := by decide +kernel
private theorem plateStats_77_36 : tailPlate 77 36 = (1554, 79365) := by decide +kernel
theorem groupStats_200_77_36 : statsWU 200 77 36 = (252525, 29910874, 12491348, 4131305374) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_201_77_36 : statsWU 201 77 36 = (254079, 30223228, 12570713, 4194088528) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_202_77_36 : statsWU 202 77 36 = (255633, 30537136, 12650078, 4257497944) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_203_77_36 : statsWU 203 77 36 = (257187, 30852598, 12729443, 4321536730) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_204_77_36 : statsWU 204 77 36 = (258741, 31169614, 12808808, 4386207994) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_205_77_36 : statsWU 205 77 36 = (260295, 31488184, 12888173, 4451514844) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_206_77_36 : statsWU 206 77 36 = (261849, 31808308, 12967538, 4517460388) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_207_77_36 : statsWU 207 77 36 = (263403, 32129986, 13046903, 4584047734) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_208_77_36 : statsWU 208 77 36 = (264957, 32453218, 13126268, 4651279990) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_242_77_36 : statsWU 242 77 36 = (317793, 44367736, 15824678, 7343089264) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_244_77_36 : statsWU 244 77 36 = (320901, 45124534, 15983408, 7527370354) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_246_77_36 : statsWU 246 77 36 = (324009, 45887548, 16142138, 7714691068) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_248_77_36 : statsWU 248 77 36 = (327117, 46656778, 16300868, 7905076270) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_252_77_36 : statsWU 252 77 36 = (333333, 48213886, 16618328, 8295139594) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_77_36
theorem groupStats_254_77_36 : statsWU 254 77 36 = (336441, 49001764, 16777058, 8494867444) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_255_77_36 : statsWU 255 77 36 = (337995, 49398034, 16856423, 8595916294) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)

def baseRank_77_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData426
def tailRank_77_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData136
theorem rank_eq_77_37 : buildWUTables 77 37 = (baseRank_77_37, tailRank_77_37) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_77_37
private theorem baseStats_77_37 : tailBase 77 37 = (59983, 3231292, 2661710, 188594342) := by decide +kernel
private theorem plateStats_77_37 : tailPlate 77 37 = (1558, 79667) := by decide +kernel
theorem groupStats_200_77_37 : statsWU 200 77 37 = (253175, 29988384, 12540418, 4141978834) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_201_77_37 : statsWU 201 77 37 = (254733, 30301542, 12620085, 4204923592) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_202_77_37 : statsWU 202 77 37 = (256291, 30616258, 12699752, 4268496224) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_204_77_37 : statsWU 204 77 37 = (259407, 31250364, 12859086, 4397537574) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_205_77_37 : statsWU 205 77 37 = (260965, 31569754, 12938753, 4463012524) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_206_77_37 : statsWU 206 77 37 = (262523, 31890702, 13018420, 4529127812) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_207_77_37 : statsWU 207 77 37 = (264081, 32213208, 13098087, 4595886554) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_208_77_37 : statsWU 208 77 37 = (265639, 32537272, 13177754, 4663291866) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_212_77_37 : statsWU 212 77 37 = (271871, 33849108, 13496422, 4939441134) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_244_77_37 : statsWU 244 77 37 = (321727, 45241204, 16045766, 7546785294) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_246_77_37 : statsWU 246 77 37 = (324843, 46006182, 16205100, 7734588172) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_257_77_37 : statsWU 257 77 37 = (341981, 50324958, 17081437, 8823091104) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece12

section BundlePiece13

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q13 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_77_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData427
def tailRank_77_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData144
theorem rank_eq_77_38 : buildWUTables 77 38 = (baseRank_77_38, tailRank_77_38) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_77_38
private theorem baseStats_77_38 : tailBase 77 38 = (60060, 3235700, 2667600, 188856200) := by decide +kernel
private theorem plateStats_77_38 : tailPlate 77 38 = (1560, 79820) := by decide +kernel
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
theorem groupStats_257_77_38 : statsWU 257 77 38 = (342420, 50389820, 17115020, 8834437040) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_258_77_38 : statsWU 258 77 38 = (343980, 50792300, 17194840, 8938276880) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_261_77_38 : statsWU 261 77 38 = (348660, 52009100, 17434300, 9254648000) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_77_38
theorem groupStats_262_77_38 : statsWU 262 77 38 = (350220, 52417820, 17514120, 9361732640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_77_38
theorem groupStats_263_77_38 : statsWU 263 77 38 = (351780, 52828100, 17593940, 9469636280) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_77_38
theorem groupStats_264_77_38 : statsWU 264 77 38 = (353340, 53239940, 17673760, 9578362040) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_265_77_38 : statsWU 265 77 38 = (354900, 53653340, 17753580, 9687913040) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_266_77_38 : statsWU 266 77 38 = (356460, 54068300, 17833400, 9798292400) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_267_77_38 : statsWU 267 77 38 = (358020, 54484820, 17913220, 9909503240) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_268_77_38 : statsWU 268 77 38 = (359580, 54902900, 17993040, 10021548680) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_269_77_38 : statsWU 269 77 38 = (361140, 55322540, 18072860, 10134431840) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_77_38
theorem groupStats_270_77_38 : statsWU 270 77 38 = (362700, 55743740, 18152680, 10248155840) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_271_77_38 : statsWU 271 77 38 = (364260, 56166500, 18232500, 10362723800) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_272_77_38 : statsWU 272 77 38 = (365820, 56590820, 18312320, 10478138840) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_273_77_38 : statsWU 273 77 38 = (367380, 57016700, 18392140, 10594404080) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_274_77_38 : statsWU 274 77 38 = (368940, 57444140, 18471960, 10711522640) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_275_77_38 : statsWU 275 77 38 = (370500, 57873140, 18551780, 10829497640) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_276_77_38 : statsWU 276 77 38 = (372060, 58303700, 18631600, 10948332200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_77_38
theorem groupStats_277_77_38 : statsWU 277 77 38 = (373620, 58735820, 18711420, 11068029440) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_278_77_38 : statsWU 278 77 38 = (375180, 59169500, 18791240, 11188592480) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)

def baseRank_77_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData427
def tailRank_77_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData144
theorem rank_eq_77_39 : buildWUTables 77 39 = (baseRank_77_39, tailRank_77_39) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_77_39
private theorem baseStats_77_39 : tailBase 77 39 = (60060, 3235700, 2667600, 188856200) := by decide +kernel
private theorem plateStats_77_39 : tailPlate 77 39 = (1560, 79820) := by decide +kernel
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
theorem groupStats_256_77_39 : statsWU 256 77 39 = (340860, 49988900, 17035200, 8731400600) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_257_77_39 : statsWU 257 77 39 = (342420, 50389820, 17115020, 8834437040) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_77_39
theorem groupStats_262_77_39 : statsWU 262 77 39 = (350220, 52417820, 17514120, 9361732640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_77_39
theorem groupStats_263_77_39 : statsWU 263 77 39 = (351780, 52828100, 17593940, 9469636280) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_264_77_39 : statsWU 264 77 39 = (353340, 53239940, 17673760, 9578362040) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_265_77_39 : statsWU 265 77 39 = (354900, 53653340, 17753580, 9687913040) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_266_77_39 : statsWU 266 77 39 = (356460, 54068300, 17833400, 9798292400) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_267_77_39 : statsWU 267 77 39 = (358020, 54484820, 17913220, 9909503240) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_268_77_39 : statsWU 268 77 39 = (359580, 54902900, 17993040, 10021548680) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_269_77_39 : statsWU 269 77 39 = (361140, 55322540, 18072860, 10134431840) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_270_77_39 : statsWU 270 77 39 = (362700, 55743740, 18152680, 10248155840) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_271_77_39 : statsWU 271 77 39 = (364260, 56166500, 18232500, 10362723800) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_272_77_39 : statsWU 272 77 39 = (365820, 56590820, 18312320, 10478138840) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_273_77_39 : statsWU 273 77 39 = (367380, 57016700, 18392140, 10594404080) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_274_77_39 : statsWU 274 77 39 = (368940, 57444140, 18471960, 10711522640) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_275_77_39 : statsWU 275 77 39 = (370500, 57873140, 18551780, 10829497640) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_276_77_39 : statsWU 276 77 39 = (372060, 58303700, 18631600, 10948332200) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_277_77_39 : statsWU 277 77 39 = (373620, 58735820, 18711420, 11068029440) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)

def baseRank_77_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData427
def tailRank_77_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData144
theorem rank_eq_77_40 : buildWUTables 77 40 = (baseRank_77_40, tailRank_77_40) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_77_40
private theorem baseStats_77_40 : tailBase 77 40 = (60060, 3235700, 2667600, 188856200) := by decide +kernel
private theorem plateStats_77_40 : tailPlate 77 40 = (1560, 79820) := by decide +kernel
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
theorem groupStats_252_77_40 : statsWU 252 77 40 = (334620, 48400820, 16715920, 8327226440) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_77_40
theorem groupStats_255_77_40 : statsWU 255 77 40 = (339300, 49589540, 16955380, 8629164440) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_256_77_40 : statsWU 256 77 40 = (340860, 49988900, 17035200, 8731400600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_77_40
theorem groupStats_257_77_40 : statsWU 257 77 40 = (342420, 50389820, 17115020, 8834437040) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_77_40
theorem groupStats_261_77_40 : statsWU 261 77 40 = (348660, 52009100, 17434300, 9254648000) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_77_40
theorem groupStats_262_77_40 : statsWU 262 77 40 = (350220, 52417820, 17514120, 9361732640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_77_40
theorem groupStats_263_77_40 : statsWU 263 77 40 = (351780, 52828100, 17593940, 9469636280) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_264_77_40 : statsWU 264 77 40 = (353340, 53239940, 17673760, 9578362040) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_265_77_40 : statsWU 265 77 40 = (354900, 53653340, 17753580, 9687913040) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_266_77_40 : statsWU 266 77 40 = (356460, 54068300, 17833400, 9798292400) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_267_77_40 : statsWU 267 77 40 = (358020, 54484820, 17913220, 9909503240) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_268_77_40 : statsWU 268 77 40 = (359580, 54902900, 17993040, 10021548680) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_269_77_40 : statsWU 269 77 40 = (361140, 55322540, 18072860, 10134431840) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_270_77_40 : statsWU 270 77 40 = (362700, 55743740, 18152680, 10248155840) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_271_77_40 : statsWU 271 77 40 = (364260, 56166500, 18232500, 10362723800) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_272_77_40 : statsWU 272 77 40 = (365820, 56590820, 18312320, 10478138840) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_273_77_40 : statsWU 273 77 40 = (367380, 57016700, 18392140, 10594404080) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_274_77_40 : statsWU 274 77 40 = (368940, 57444140, 18471960, 10711522640) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_275_77_40 : statsWU 275 77 40 = (370500, 57873140, 18551780, 10829497640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_77_40
theorem groupStats_276_77_40 : statsWU 276 77 40 = (372060, 58303700, 18631600, 10948332200) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)

def baseRank_77_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData427
def tailRank_77_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData144
theorem rank_eq_77_41 : buildWUTables 77 41 = (baseRank_77_41, tailRank_77_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_77_41
private theorem baseStats_77_41 : tailBase 77 41 = (60060, 3235700, 2667600, 188856200) := by decide +kernel
private theorem plateStats_77_41 : tailPlate 77 41 = (1560, 79820) := by decide +kernel
theorem groupStats_234_77_41 : statsWU 234 77 41 = (306540, 41563340, 15279160, 6661544240) :=
  statsWU_of_cached (by decide) baseStats_77_41 plateStats_77_41 (by decide +kernel)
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
theorem groupStats_252_77_41 : statsWU 252 77 41 = (334620, 48400820, 16715920, 8327226440) :=
  statsWU_of_cached (by decide) baseStats_77_41 plateStats_77_41 (by decide +kernel)
theorem groupStats_256_77_41 : statsWU 256 77 41 = (340860, 49988900, 17035200, 8731400600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_77_41
theorem groupStats_257_77_41 : statsWU 257 77 41 = (342420, 50389820, 17115020, 8834437040) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_77_41
theorem groupStats_261_77_41 : statsWU 261 77 41 = (348660, 52009100, 17434300, 9254648000) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_77_41
theorem groupStats_262_77_41 : statsWU 262 77 41 = (350220, 52417820, 17514120, 9361732640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_77_41
theorem groupStats_263_77_41 : statsWU 263 77 41 = (351780, 52828100, 17593940, 9469636280) :=
  statsWU_of_cached (by decide) baseStats_77_41 plateStats_77_41 (by decide +kernel)
theorem groupStats_264_77_41 : statsWU 264 77 41 = (353340, 53239940, 17673760, 9578362040) :=
  statsWU_of_cached (by decide) baseStats_77_41 plateStats_77_41 (by decide +kernel)
theorem groupStats_265_77_41 : statsWU 265 77 41 = (354900, 53653340, 17753580, 9687913040) :=
  statsWU_of_cached (by decide) baseStats_77_41 plateStats_77_41 (by decide +kernel)
theorem groupStats_266_77_41 : statsWU 266 77 41 = (356460, 54068300, 17833400, 9798292400) :=
  statsWU_of_cached (by decide) baseStats_77_41 plateStats_77_41 (by decide +kernel)
theorem groupStats_267_77_41 : statsWU 267 77 41 = (358020, 54484820, 17913220, 9909503240) :=
  statsWU_of_cached (by decide) baseStats_77_41 plateStats_77_41 (by decide +kernel)
theorem groupStats_268_77_41 : statsWU 268 77 41 = (359580, 54902900, 17993040, 10021548680) :=
  statsWU_of_cached (by decide) baseStats_77_41 plateStats_77_41 (by decide +kernel)
theorem groupStats_269_77_41 : statsWU 269 77 41 = (361140, 55322540, 18072860, 10134431840) :=
  statsWU_of_cached (by decide) baseStats_77_41 plateStats_77_41 (by decide +kernel)
theorem groupStats_270_77_41 : statsWU 270 77 41 = (362700, 55743740, 18152680, 10248155840) :=
  statsWU_of_cached (by decide) baseStats_77_41 plateStats_77_41 (by decide +kernel)
theorem groupStats_271_77_41 : statsWU 271 77 41 = (364260, 56166500, 18232500, 10362723800) :=
  statsWU_of_cached (by decide) baseStats_77_41 plateStats_77_41 (by decide +kernel)
theorem groupStats_272_77_41 : statsWU 272 77 41 = (365820, 56590820, 18312320, 10478138840) :=
  statsWU_of_cached (by decide) baseStats_77_41 plateStats_77_41 (by decide +kernel)
theorem groupStats_273_77_41 : statsWU 273 77 41 = (367380, 57016700, 18392140, 10594404080) :=
  statsWU_of_cached (by decide) baseStats_77_41 plateStats_77_41 (by decide +kernel)
theorem groupStats_274_77_41 : statsWU 274 77 41 = (368940, 57444140, 18471960, 10711522640) :=
  statsWU_of_cached (by decide) baseStats_77_41 plateStats_77_41 (by decide +kernel)
theorem groupStats_275_77_41 : statsWU 275 77 41 = (370500, 57873140, 18551780, 10829497640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_77_41

def baseRank_77_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData427
def tailRank_77_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData144
theorem rank_eq_77_42 : buildWUTables 77 42 = (baseRank_77_42, tailRank_77_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_77_42
private theorem baseStats_77_42 : tailBase 77 42 = (60060, 3235700, 2667600, 188856200) := by decide +kernel
private theorem plateStats_77_42 : tailPlate 77 42 = (1560, 79820) := by decide +kernel
theorem groupStats_234_77_42 : statsWU 234 77 42 = (306540, 41563340, 15279160, 6661544240) :=
  statsWU_of_cached (by decide) baseStats_77_42 plateStats_77_42 (by decide +kernel)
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
theorem groupStats_252_77_42 : statsWU 252 77 42 = (334620, 48400820, 16715920, 8327226440) :=
  statsWU_of_cached (by decide) baseStats_77_42 plateStats_77_42 (by decide +kernel)
theorem groupStats_256_77_42 : statsWU 256 77 42 = (340860, 49988900, 17035200, 8731400600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_77_42
theorem groupStats_257_77_42 : statsWU 257 77 42 = (342420, 50389820, 17115020, 8834437040) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_77_42
theorem groupStats_261_77_42 : statsWU 261 77 42 = (348660, 52009100, 17434300, 9254648000) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_77_42
theorem groupStats_262_77_42 : statsWU 262 77 42 = (350220, 52417820, 17514120, 9361732640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_77_42
theorem groupStats_263_77_42 : statsWU 263 77 42 = (351780, 52828100, 17593940, 9469636280) :=
  statsWU_of_cached (by decide) baseStats_77_42 plateStats_77_42 (by decide +kernel)
theorem groupStats_264_77_42 : statsWU 264 77 42 = (353340, 53239940, 17673760, 9578362040) :=
  statsWU_of_cached (by decide) baseStats_77_42 plateStats_77_42 (by decide +kernel)
theorem groupStats_265_77_42 : statsWU 265 77 42 = (354900, 53653340, 17753580, 9687913040) :=
  statsWU_of_cached (by decide) baseStats_77_42 plateStats_77_42 (by decide +kernel)
theorem groupStats_266_77_42 : statsWU 266 77 42 = (356460, 54068300, 17833400, 9798292400) :=
  statsWU_of_cached (by decide) baseStats_77_42 plateStats_77_42 (by decide +kernel)
theorem groupStats_267_77_42 : statsWU 267 77 42 = (358020, 54484820, 17913220, 9909503240) :=
  statsWU_of_cached (by decide) baseStats_77_42 plateStats_77_42 (by decide +kernel)
theorem groupStats_268_77_42 : statsWU 268 77 42 = (359580, 54902900, 17993040, 10021548680) :=
  statsWU_of_cached (by decide) baseStats_77_42 plateStats_77_42 (by decide +kernel)
theorem groupStats_269_77_42 : statsWU 269 77 42 = (361140, 55322540, 18072860, 10134431840) :=
  statsWU_of_cached (by decide) baseStats_77_42 plateStats_77_42 (by decide +kernel)
theorem groupStats_270_77_42 : statsWU 270 77 42 = (362700, 55743740, 18152680, 10248155840) :=
  statsWU_of_cached (by decide) baseStats_77_42 plateStats_77_42 (by decide +kernel)
theorem groupStats_271_77_42 : statsWU 271 77 42 = (364260, 56166500, 18232500, 10362723800) :=
  statsWU_of_cached (by decide) baseStats_77_42 plateStats_77_42 (by decide +kernel)
theorem groupStats_272_77_42 : statsWU 272 77 42 = (365820, 56590820, 18312320, 10478138840) :=
  statsWU_of_cached (by decide) baseStats_77_42 plateStats_77_42 (by decide +kernel)
theorem groupStats_273_77_42 : statsWU 273 77 42 = (367380, 57016700, 18392140, 10594404080) :=
  statsWU_of_cached (by decide) baseStats_77_42 plateStats_77_42 (by decide +kernel)
theorem groupStats_274_77_42 : statsWU 274 77 42 = (368940, 57444140, 18471960, 10711522640) :=
  statsWU_of_cached (by decide) baseStats_77_42 plateStats_77_42 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece13

section BundlePiece14

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q14 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_78_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData428
def tailRank_78_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData123
theorem rank_eq_78_35 : buildWUTables 78 35 = (baseRank_78_35, tailRank_78_35) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_78_35
private theorem baseStats_78_35 : tailBase 78 35 = (61776, 3369828, 2760954, 199224564) := by decide +kernel
private theorem plateStats_78_35 : tailPlate 78 35 = (1584, 81726) := by decide +kernel
theorem groupStats_248_78_35 : statsWU 248 78 35 = (332640, 47520660, 16736100, 8055815460) :=
  statsWU_of_cached (by decide) baseStats_78_35 plateStats_78_35 (by decide +kernel)
theorem groupStats_250_78_35 : statsWU 250 78 35 = (335808, 48311076, 16899552, 8253025044) :=
  statsWU_of_cached (by decide) baseStats_78_35 plateStats_78_35 (by decide +kernel)
theorem groupStats_251_78_35 : statsWU 251 78 35 = (337392, 48708660, 16981278, 8352818628) :=
  statsWU_of_cached (by decide) baseStats_78_35 plateStats_78_35 (by decide +kernel)
theorem groupStats_252_78_35 : statsWU 252 78 35 = (338976, 49107828, 17063004, 8453408964) :=
  statsWU_of_cached (by decide) baseStats_78_35 plateStats_78_35 (by decide +kernel)
theorem groupStats_253_78_35 : statsWU 253 78 35 = (340560, 49508580, 17144730, 8554799220) :=
  statsWU_of_cached (by decide) baseStats_78_35 plateStats_78_35 (by decide +kernel)
theorem groupStats_254_78_35 : statsWU 254 78 35 = (342144, 49910916, 17226456, 8656992564) :=
  statsWU_of_cached (by decide) baseStats_78_35 plateStats_78_35 (by decide +kernel)
theorem groupStats_255_78_35 : statsWU 255 78 35 = (343728, 50314836, 17308182, 8759992164) :=
  statsWU_of_cached (by decide) baseStats_78_35 plateStats_78_35 (by decide +kernel)
theorem groupStats_256_78_35 : statsWU 256 78 35 = (345312, 50720340, 17389908, 8863801188) :=
  statsWU_of_cached (by decide) baseStats_78_35 plateStats_78_35 (by decide +kernel)

def baseRank_78_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData429
def tailRank_78_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData130
theorem rank_eq_78_36 : buildWUTables 78 36 = (baseRank_78_36, tailRank_78_36) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_78_36
private theorem baseStats_78_36 : tailBase 78 36 = (62049, 3385648, 2781401, 200176438) := by decide +kernel
private theorem plateStats_78_36 : tailPlate 78 36 = (1591, 82251) := by decide +kernel
theorem groupStats_203_78_36 : statsWU 203 78 36 = (262515, 31551121, 13145027, 4422625207) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_203_78_36
theorem groupStats_204_78_36 : statsWU 204 78 36 = (264106, 31875685, 13227278, 4488836263) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_205_78_36 : statsWU 205 78 36 = (265697, 32201840, 13309529, 4555698038) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_205_78_36
theorem groupStats_206_78_36 : statsWU 206 78 36 = (267288, 32529586, 13391780, 4623213714) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_207_78_36 : statsWU 207 78 36 = (268879, 32858923, 13474031, 4691386473) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_208_78_36 : statsWU 208 78 36 = (270470, 33189851, 13556282, 4760219497) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_209_78_36 : statsWU 209 78 36 = (272061, 33522370, 13638533, 4829715968) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_210_78_36 : statsWU 210 78 36 = (273652, 33856480, 13720784, 4899879068) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_211_78_36 : statsWU 211 78 36 = (275243, 34192181, 13803035, 4970711979) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_251_78_36 : statsWU 251 78 36 = (338883, 48924841, 17093075, 8389802799) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_252_78_36 : statsWU 252 78 36 = (340474, 49325773, 17175326, 8490837663) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_253_78_36 : statsWU 253 78 36 = (342065, 49728296, 17257577, 8592675982) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_254_78_36 : statsWU 254 78 36 = (343656, 50132410, 17339828, 8695320938) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_255_78_36 : statsWU 255 78 36 = (345247, 50538115, 17422079, 8798775713) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_256_78_36 : statsWU 256 78 36 = (346838, 50945411, 17504330, 8903043489) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_260_78_36 : statsWU 260 78 36 = (353202, 52590505, 17833334, 9328308243) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)

def baseRank_78_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData430
def tailRank_78_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData137
theorem rank_eq_78_37 : buildWUTables 78 37 = (baseRank_78_37, tailRank_78_37) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_78_37
private theorem baseStats_78_37 : tailBase 78 37 = (62244, 3396953, 2796211, 200856733) := by decide +kernel
private theorem plateStats_78_37 : tailPlate 78 37 = (1596, 82631) := by decide +kernel
theorem groupStats_203_78_37 : statsWU 203 78 37 = (263340, 31650941, 13207717, 4436575297) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_203_78_37
theorem groupStats_205_78_37 : statsWU 205 78 37 = (266532, 32303705, 13372979, 4570066333) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_205_78_37
theorem groupStats_206_78_37 : statsWU 206 78 37 = (268128, 32632481, 13455610, 4637794189) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_207_78_37 : statsWU 207 78 37 = (269724, 32962853, 13538241, 4706181193) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_209_78_37 : statsWU 209 78 37 = (272916, 33628385, 13703503, 4844945413) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_211_78_37 : statsWU 211 78 37 = (276108, 34300301, 13868765, 4986384529) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_213_78_37 : statsWU 213 78 37 = (279300, 34978601, 14034027, 5130524077) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_249_78_37 : statsWU 249 78 37 = (336756, 48279665, 17008743, 8215920853) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_251_78_37 : statsWU 251 78 37 = (339948, 49079261, 17174005, 8416220449) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_252_78_37 : statsWU 252 78 37 = (341544, 49481453, 17256636, 8517572833) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_260_78_37 : statsWU 260 78 37 = (354312, 52756445, 17917684, 9357675313) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)

def baseRank_78_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData431
def tailRank_78_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData145
theorem rank_eq_78_38 : buildWUTables 78 38 = (baseRank_78_38, tailRank_78_38) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_78_38
private theorem baseStats_78_38 : tailBase 78 38 = (62361, 3403738, 2805218, 201265064) := by decide +kernel
private theorem plateStats_78_38 : tailPlate 78 38 = (1599, 82862) := by decide +kernel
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
theorem groupStats_249_78_38 : statsWU 249 78 38 = (337389, 48370816, 17057482, 8231395094) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_250_78_38 : statsWU 250 78 38 = (338988, 48770566, 17140344, 8331332594) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_250_78_38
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
theorem groupStats_259_78_38 : statsWU 259 78 38 = (353379, 52440271, 17886102, 9267203309) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_260_78_38 : statsWU 260 78 38 = (354978, 52856011, 17968964, 9375295709) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_261_78_38 : statsWU 261 78 38 = (356577, 53273350, 18051826, 9484221188) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_262_78_38 : statsWU 262 78 38 = (358176, 53692288, 18134688, 9593982944) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_78_38
theorem groupStats_263_78_38 : statsWU 263 78 38 = (359775, 54112825, 18217550, 9704584175) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_265_78_38 : statsWU 265 78 38 = (362973, 54958696, 18383274, 9928317854) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_266_78_38 : statsWU 266 78 38 = (364572, 55384030, 18466136, 10041456698) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_267_78_38 : statsWU 267 78 38 = (366171, 55810963, 18548998, 10155447809) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_268_78_38 : statsWU 268 78 38 = (367770, 56239495, 18631860, 10270294385) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_269_78_38 : statsWU 269 78 38 = (369369, 56669626, 18714722, 10385999624) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_270_78_38 : statsWU 270 78 38 = (370968, 57101356, 18797584, 10502566724) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_78_38
theorem groupStats_271_78_38 : statsWU 271 78 38 = (372567, 57534685, 18880446, 10619998883) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_78_38
theorem groupStats_272_78_38 : statsWU 272 78 38 = (374166, 57969613, 18963308, 10738299299) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_78_38
theorem groupStats_273_78_38 : statsWU 273 78 38 = (375765, 58406140, 19046170, 10857471170) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_274_78_38 : statsWU 274 78 38 = (377364, 58844266, 19129032, 10977517694) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_275_78_38 : statsWU 275 78 38 = (378963, 59283991, 19211894, 11098442069) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_276_78_38 : statsWU 276 78 38 = (380562, 59725315, 19294756, 11220247493) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_78_38
theorem groupStats_277_78_38 : statsWU 277 78 38 = (382161, 60168238, 19377618, 11342937164) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_78_38
theorem groupStats_278_78_38 : statsWU 278 78 38 = (383760, 60612760, 19460480, 11466514280) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_78_38
theorem groupStats_279_78_38 : statsWU 279 78 38 = (385359, 61058881, 19543342, 11590982039) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_78_38

def baseRank_78_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData432
def tailRank_78_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData152
theorem rank_eq_78_39 : buildWUTables 78 39 = (baseRank_78_39, tailRank_78_39) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_78_39
private theorem baseStats_78_39 : tailBase 78 39 = (62400, 3406000, 2808260, 201401200) := by decide +kernel
private theorem plateStats_78_39 : tailPlate 78 39 = (1600, 82940) := by decide +kernel
theorem groupStats_232_78_39 : statsWU 232 78 39 = (310400, 41846000, 15663960, 6656097200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_232_78_39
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
theorem groupStats_248_78_39 : statsWU 248 78 39 = (336000, 48002800, 16991000, 8137351600) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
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
theorem groupStats_259_78_39 : statsWU 259 78 39 = (353600, 52473200, 17903340, 9273009200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_260_78_39 : statsWU 260 78 39 = (355200, 52889200, 17986280, 9381169200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_261_78_39 : statsWU 261 78 39 = (356800, 53306800, 18069220, 9490162800) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_262_78_39 : statsWU 262 78 39 = (358400, 53726000, 18152160, 9599993200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_265_78_39 : statsWU 265 78 39 = (363200, 54993200, 18400980, 9934537200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_78_39
theorem groupStats_266_78_39 : statsWU 266 78 39 = (364800, 55418800, 18483920, 10047746800) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_267_78_39 : statsWU 267 78 39 = (366400, 55846000, 18566860, 10161809200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_268_78_39 : statsWU 268 78 39 = (368000, 56274800, 18649800, 10276727600) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_269_78_39 : statsWU 269 78 39 = (369600, 56705200, 18732740, 10392505200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_78_39
theorem groupStats_270_78_39 : statsWU 270 78 39 = (371200, 57137200, 18815680, 10509145200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_78_39
theorem groupStats_271_78_39 : statsWU 271 78 39 = (372800, 57570800, 18898620, 10626650800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_78_39
theorem groupStats_272_78_39 : statsWU 272 78 39 = (374400, 58006000, 18981560, 10745025200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_273_78_39 : statsWU 273 78 39 = (376000, 58442800, 19064500, 10864271600) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_274_78_39 : statsWU 274 78 39 = (377600, 58881200, 19147440, 10984393200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_275_78_39 : statsWU 275 78 39 = (379200, 59321200, 19230380, 11105393200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_276_78_39 : statsWU 276 78 39 = (380800, 59762800, 19313320, 11227274800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_78_39
theorem groupStats_277_78_39 : statsWU 277 78 39 = (382400, 60206000, 19396260, 11350041200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_78_39
theorem groupStats_278_78_39 : statsWU 278 78 39 = (384000, 60650800, 19479200, 11473695600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_78_39


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece14

section BundlePiece15

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q15 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_78_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData432
def tailRank_78_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData152
theorem rank_eq_78_40 : buildWUTables 78 40 = (baseRank_78_40, tailRank_78_40) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_78_40
private theorem baseStats_78_40 : tailBase 78 40 = (62400, 3406000, 2808260, 201401200) := by decide +kernel
private theorem plateStats_78_40 : tailPlate 78 40 = (1600, 82940) := by decide +kernel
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
theorem groupStats_248_78_40 : statsWU 248 78 40 = (336000, 48002800, 16991000, 8137351600) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_249_78_40 : statsWU 249 78 40 = (337600, 48401200, 17073940, 8236553200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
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
theorem groupStats_258_78_40 : statsWU 258 78 40 = (352000, 52058800, 17820400, 9165679600) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_259_78_40 : statsWU 259 78 40 = (353600, 52473200, 17903340, 9273009200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_260_78_40 : statsWU 260 78 40 = (355200, 52889200, 17986280, 9381169200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_261_78_40 : statsWU 261 78 40 = (356800, 53306800, 18069220, 9490162800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_78_40
theorem groupStats_265_78_40 : statsWU 265 78 40 = (363200, 54993200, 18400980, 9934537200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_267_78_40 : statsWU 267 78 40 = (366400, 55846000, 18566860, 10161809200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_268_78_40 : statsWU 268 78 40 = (368000, 56274800, 18649800, 10276727600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_78_40
theorem groupStats_269_78_40 : statsWU 269 78 40 = (369600, 56705200, 18732740, 10392505200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_78_40
theorem groupStats_270_78_40 : statsWU 270 78 40 = (371200, 57137200, 18815680, 10509145200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_78_40
theorem groupStats_271_78_40 : statsWU 271 78 40 = (372800, 57570800, 18898620, 10626650800) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_272_78_40 : statsWU 272 78 40 = (374400, 58006000, 18981560, 10745025200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_273_78_40 : statsWU 273 78 40 = (376000, 58442800, 19064500, 10864271600) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_274_78_40 : statsWU 274 78 40 = (377600, 58881200, 19147440, 10984393200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_275_78_40 : statsWU 275 78 40 = (379200, 59321200, 19230380, 11105393200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_276_78_40 : statsWU 276 78 40 = (380800, 59762800, 19313320, 11227274800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_78_40
theorem groupStats_277_78_40 : statsWU 277 78 40 = (382400, 60206000, 19396260, 11350041200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_78_40

def baseRank_78_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData432
def tailRank_78_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData152
theorem rank_eq_78_41 : buildWUTables 78 41 = (baseRank_78_41, tailRank_78_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_78_41
private theorem baseStats_78_41 : tailBase 78 41 = (62400, 3406000, 2808260, 201401200) := by decide +kernel
private theorem plateStats_78_41 : tailPlate 78 41 = (1600, 82940) := by decide +kernel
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
theorem groupStats_248_78_41 : statsWU 248 78 41 = (336000, 48002800, 16991000, 8137351600) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_249_78_41 : statsWU 249 78 41 = (337600, 48401200, 17073940, 8236553200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_250_78_41 : statsWU 250 78 41 = (339200, 48801200, 17156880, 8336553200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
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
theorem groupStats_258_78_41 : statsWU 258 78 41 = (352000, 52058800, 17820400, 9165679600) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_259_78_41 : statsWU 259 78 41 = (353600, 52473200, 17903340, 9273009200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_260_78_41 : statsWU 260 78 41 = (355200, 52889200, 17986280, 9381169200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_261_78_41 : statsWU 261 78 41 = (356800, 53306800, 18069220, 9490162800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_78_41
theorem groupStats_262_78_41 : statsWU 262 78 41 = (358400, 53726000, 18152160, 9599993200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_78_41
theorem groupStats_263_78_41 : statsWU 263 78 41 = (360000, 54146800, 18235100, 9710663600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_78_41
theorem groupStats_266_78_41 : statsWU 266 78 41 = (364800, 55418800, 18483920, 10047746800) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_267_78_41 : statsWU 267 78 41 = (366400, 55846000, 18566860, 10161809200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_268_78_41 : statsWU 268 78 41 = (368000, 56274800, 18649800, 10276727600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_78_41
theorem groupStats_269_78_41 : statsWU 269 78 41 = (369600, 56705200, 18732740, 10392505200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_78_41
theorem groupStats_270_78_41 : statsWU 270 78 41 = (371200, 57137200, 18815680, 10509145200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_78_41
theorem groupStats_271_78_41 : statsWU 271 78 41 = (372800, 57570800, 18898620, 10626650800) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_272_78_41 : statsWU 272 78 41 = (374400, 58006000, 18981560, 10745025200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_273_78_41 : statsWU 273 78 41 = (376000, 58442800, 19064500, 10864271600) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_274_78_41 : statsWU 274 78 41 = (377600, 58881200, 19147440, 10984393200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_275_78_41 : statsWU 275 78 41 = (379200, 59321200, 19230380, 11105393200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_276_78_41 : statsWU 276 78 41 = (380800, 59762800, 19313320, 11227274800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_78_41

def baseRank_78_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData432
def tailRank_78_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData152
theorem rank_eq_78_42 : buildWUTables 78 42 = (baseRank_78_42, tailRank_78_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_78_42
private theorem baseStats_78_42 : tailBase 78 42 = (62400, 3406000, 2808260, 201401200) := by decide +kernel
private theorem plateStats_78_42 : tailPlate 78 42 = (1600, 82940) := by decide +kernel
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
theorem groupStats_248_78_42 : statsWU 248 78 42 = (336000, 48002800, 16991000, 8137351600) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_249_78_42 : statsWU 249 78 42 = (337600, 48401200, 17073940, 8236553200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_250_78_42 : statsWU 250 78 42 = (339200, 48801200, 17156880, 8336553200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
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
theorem groupStats_258_78_42 : statsWU 258 78 42 = (352000, 52058800, 17820400, 9165679600) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_259_78_42 : statsWU 259 78 42 = (353600, 52473200, 17903340, 9273009200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_260_78_42 : statsWU 260 78 42 = (355200, 52889200, 17986280, 9381169200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_261_78_42 : statsWU 261 78 42 = (356800, 53306800, 18069220, 9490162800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_78_42
theorem groupStats_262_78_42 : statsWU 262 78 42 = (358400, 53726000, 18152160, 9599993200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_78_42
theorem groupStats_263_78_42 : statsWU 263 78 42 = (360000, 54146800, 18235100, 9710663600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_78_42
theorem groupStats_266_78_42 : statsWU 266 78 42 = (364800, 55418800, 18483920, 10047746800) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_267_78_42 : statsWU 267 78 42 = (366400, 55846000, 18566860, 10161809200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_268_78_42 : statsWU 268 78 42 = (368000, 56274800, 18649800, 10276727600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_78_42
theorem groupStats_269_78_42 : statsWU 269 78 42 = (369600, 56705200, 18732740, 10392505200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_78_42
theorem groupStats_270_78_42 : statsWU 270 78 42 = (371200, 57137200, 18815680, 10509145200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_78_42
theorem groupStats_271_78_42 : statsWU 271 78 42 = (372800, 57570800, 18898620, 10626650800) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_272_78_42 : statsWU 272 78 42 = (374400, 58006000, 18981560, 10745025200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_273_78_42 : statsWU 273 78 42 = (376000, 58442800, 19064500, 10864271600) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_274_78_42 : statsWU 274 78 42 = (377600, 58881200, 19147440, 10984393200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_275_78_42 : statsWU 275 78 42 = (379200, 59321200, 19230380, 11105393200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)

def baseRank_79_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData433
def tailRank_79_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData131
theorem rank_eq_79_36 : buildWUTables 79 36 = (baseRank_79_36, tailRank_79_36) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_36
private theorem baseStats_79_36 : tailBase 79 36 = (64306, 3553924, 2916266, 212835766) := by decide +kernel
private theorem plateStats_79_36 : tailPlate 79 36 = (1628, 85174) := by decide +kernel
theorem groupStats_203_79_36 : statsWU 203 79 36 = (267806, 32247424, 13563016, 4523576266) :=
  statsWU_of_cached (by decide) baseStats_79_36 plateStats_79_36 (by decide +kernel)
theorem groupStats_207_79_36 : statsWU 207 79 36 = (274318, 33585640, 13903712, 4798587794) :=
  statsWU_of_cached (by decide) baseStats_79_36 plateStats_79_36 (by decide +kernel)
theorem groupStats_208_79_36 : statsWU 208 79 36 = (275946, 33924264, 13988886, 4869021586) :=
  statsWU_of_cached (by decide) baseStats_79_36 plateStats_79_36 (by decide +kernel)
theorem groupStats_226_79_36 : statsWU 226 79 36 = (305250, 40297884, 15522018, 6256072702) :=
  statsWU_of_cached (by decide) baseStats_79_36 plateStats_79_36 (by decide +kernel)
theorem groupStats_257_79_36 : statsWU 257 79 36 = (355718, 52511140, 18162412, 9215718094) :=
  statsWU_of_cached (by decide) baseStats_79_36 plateStats_79_36 (by decide +kernel)
theorem groupStats_258_79_36 : statsWU 258 79 36 = (357346, 52931164, 18247586, 9324084286) :=
  statsWU_of_cached (by decide) baseStats_79_36 plateStats_79_36 (by decide +kernel)
theorem groupStats_274_79_36 : statsWU 274 79 36 = (383394, 59872956, 19610370, 11174625374) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_79_36

def baseRank_79_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData434
def tailRank_79_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData138
theorem rank_eq_79_37 : buildWUTables 79 37 = (baseRank_79_37, tailRank_79_37) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_37
private theorem baseStats_79_37 : tailBase 79 37 = (64543, 3567839, 2934379, 213683899) := by decide +kernel
private theorem plateStats_79_37 : tailPlate 79 37 = (1634, 85633) := by decide +kernel
theorem groupStats_203_79_37 : statsWU 203 79 37 = (268793, 32367089, 13638504, 4540311649) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_207_79_37 : statsWU 207 79 37 = (275329, 33710237, 13981036, 4816336733) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_208_79_37 : statsWU 208 79 37 = (276963, 34050109, 14066669, 4887030109) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_216_79_37 : statsWU 216 79 37 = (290035, 36827909, 14751733, 5477381237) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_256_79_37 : statsWU 256 79 37 = (355395, 52285549, 18177053, 9141822317) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_257_79_37 : statsWU 257 79 37 = (357029, 52705487, 18262686, 9249746383) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece15

section BundlePiece16

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q16 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_79_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData435
def tailRank_79_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData146
theorem rank_eq_79_38 : buildWUTables 79 38 = (baseRank_79_38, tailRank_79_38) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_38
private theorem baseStats_79_38 : tailBase 79 38 = (64701, 3577119, 2946619, 214249581) := by decide +kernel
private theorem plateStats_79_38 : tailPlate 79 38 = (1638, 85943) := by decide +kernel
theorem groupStats_255_79_38 : statsWU 255 79 38 = (354627, 51994761, 18158530, 9056895939) :=
  statsWU_of_cached (by decide) baseStats_79_38 plateStats_79_38 (by decide +kernel)
theorem groupStats_256_79_38 : statsWU 256 79 38 = (356265, 52414089, 18244473, 9164243907) :=
  statsWU_of_cached (by decide) baseStats_79_38 plateStats_79_38 (by decide +kernel)

def baseRank_79_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData436
def tailRank_79_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData153
theorem rank_eq_79_39 : buildWUTables 79 39 = (baseRank_79_39, tailRank_79_39) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_39
private theorem baseStats_79_39 : tailBase 79 39 = (64780, 3581760, 2952820, 214532500) := by decide +kernel
private theorem plateStats_79_39 : tailPlate 79 39 = (1640, 86100) := by decide +kernel
theorem groupStats_243_79_39 : statsWU 243 79 39 = (335380, 47148360, 17159320, 7842656300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_79_39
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
theorem groupStats_250_79_39 : statsWU 250 79 39 = (346860, 49983920, 17762020, 8543085540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_250_79_39
theorem groupStats_251_79_39 : statsWU 251 79 39 = (348500, 50395560, 17848120, 8646407180) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_251_79_39
theorem groupStats_252_79_39 : statsWU 252 79 39 = (350140, 50808840, 17934220, 8750553740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_79_39
theorem groupStats_253_79_39 : statsWU 253 79 39 = (351780, 51223760, 18020320, 8855528500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_79_39
theorem groupStats_254_79_39 : statsWU 254 79 39 = (353420, 51640320, 18106420, 8961334740) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_255_79_39 : statsWU 255 79 39 = (355060, 52058520, 18192520, 9067975740) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_256_79_39 : statsWU 256 79 39 = (356700, 52478360, 18278620, 9175454780) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_257_79_39 : statsWU 257 79 39 = (358340, 52899840, 18364720, 9283775140) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_258_79_39 : statsWU 258 79 39 = (359980, 53322960, 18450820, 9392940100) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_259_79_39 : statsWU 259 79 39 = (361620, 53747720, 18536920, 9502952940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_79_39
theorem groupStats_260_79_39 : statsWU 260 79 39 = (363260, 54174120, 18623020, 9613816940) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_261_79_39 : statsWU 261 79 39 = (364900, 54602160, 18709120, 9725535380) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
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
theorem groupStats_267_79_39 : statsWU 267 79 39 = (374740, 57204840, 19225720, 10413972940) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_268_79_39 : statsWU 268 79 39 = (376380, 57644360, 19311820, 10531764300) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_269_79_39 : statsWU 269 79 39 = (378020, 58085520, 19397920, 10650436340) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_270_79_39 : statsWU 270 79 39 = (379660, 58528320, 19484020, 10769992340) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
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
theorem groupStats_285_79_39 : statsWU 285 79 39 = (404260, 65367120, 20775520, 12671637940) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)

def baseRank_79_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData436
def tailRank_79_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData153
theorem rank_eq_79_40 : buildWUTables 79 40 = (baseRank_79_40, tailRank_79_40) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_40
private theorem baseStats_79_40 : tailBase 79 40 = (64780, 3581760, 2952820, 214532500) := by decide +kernel
private theorem plateStats_79_40 : tailPlate 79 40 = (1640, 86100) := by decide +kernel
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
theorem groupStats_249_79_40 : statsWU 249 79 40 = (345220, 49573920, 17675920, 8440585540) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_250_79_40 : statsWU 250 79 40 = (346860, 49983920, 17762020, 8543085540) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_251_79_40 : statsWU 251 79 40 = (348500, 50395560, 17848120, 8646407180) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_251_79_40
theorem groupStats_252_79_40 : statsWU 252 79 40 = (350140, 50808840, 17934220, 8750553740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_79_40
theorem groupStats_253_79_40 : statsWU 253 79 40 = (351780, 51223760, 18020320, 8855528500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_79_40
theorem groupStats_254_79_40 : statsWU 254 79 40 = (353420, 51640320, 18106420, 8961334740) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_255_79_40 : statsWU 255 79 40 = (355060, 52058520, 18192520, 9067975740) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_256_79_40 : statsWU 256 79 40 = (356700, 52478360, 18278620, 9175454780) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_257_79_40 : statsWU 257 79 40 = (358340, 52899840, 18364720, 9283775140) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_258_79_40 : statsWU 258 79 40 = (359980, 53322960, 18450820, 9392940100) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_79_40
theorem groupStats_259_79_40 : statsWU 259 79 40 = (361620, 53747720, 18536920, 9502952940) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_260_79_40 : statsWU 260 79 40 = (363260, 54174120, 18623020, 9613816940) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_261_79_40 : statsWU 261 79 40 = (364900, 54602160, 18709120, 9725535380) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_262_79_40 : statsWU 262 79 40 = (366540, 55031840, 18795220, 9838111540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_79_40
theorem groupStats_263_79_40 : statsWU 263 79 40 = (368180, 55463160, 18881320, 9951548700) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_79_40
theorem groupStats_264_79_40 : statsWU 264 79 40 = (369820, 55896120, 18967420, 10065850140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_79_40
theorem groupStats_266_79_40 : statsWU 266 79 40 = (373100, 56766960, 19139620, 10297058980) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_267_79_40 : statsWU 267 79 40 = (374740, 57204840, 19225720, 10413972940) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_268_79_40 : statsWU 268 79 40 = (376380, 57644360, 19311820, 10531764300) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_269_79_40 : statsWU 269 79 40 = (378020, 58085520, 19397920, 10650436340) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_270_79_40 : statsWU 270 79 40 = (379660, 58528320, 19484020, 10769992340) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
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

def baseRank_79_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData436
def tailRank_79_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData153
theorem rank_eq_79_41 : buildWUTables 79 41 = (baseRank_79_41, tailRank_79_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_41
private theorem baseStats_79_41 : tailBase 79 41 = (64780, 3581760, 2952820, 214532500) := by decide +kernel
private theorem plateStats_79_41 : tailPlate 79 41 = (1640, 86100) := by decide +kernel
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
theorem groupStats_249_79_41 : statsWU 249 79 41 = (345220, 49573920, 17675920, 8440585540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_249_79_41
theorem groupStats_250_79_41 : statsWU 250 79 41 = (346860, 49983920, 17762020, 8543085540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_250_79_41
theorem groupStats_251_79_41 : statsWU 251 79 41 = (348500, 50395560, 17848120, 8646407180) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_251_79_41
theorem groupStats_252_79_41 : statsWU 252 79 41 = (350140, 50808840, 17934220, 8750553740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_79_41
theorem groupStats_253_79_41 : statsWU 253 79 41 = (351780, 51223760, 18020320, 8855528500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_79_41
theorem groupStats_254_79_41 : statsWU 254 79 41 = (353420, 51640320, 18106420, 8961334740) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_255_79_41 : statsWU 255 79 41 = (355060, 52058520, 18192520, 9067975740) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_256_79_41 : statsWU 256 79 41 = (356700, 52478360, 18278620, 9175454780) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_257_79_41 : statsWU 257 79 41 = (358340, 52899840, 18364720, 9283775140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_79_41
theorem groupStats_258_79_41 : statsWU 258 79 41 = (359980, 53322960, 18450820, 9392940100) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_79_41
theorem groupStats_259_79_41 : statsWU 259 79 41 = (361620, 53747720, 18536920, 9502952940) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_260_79_41 : statsWU 260 79 41 = (363260, 54174120, 18623020, 9613816940) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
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
theorem groupStats_266_79_41 : statsWU 266 79 41 = (373100, 56766960, 19139620, 10297058980) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_267_79_41 : statsWU 267 79 41 = (374740, 57204840, 19225720, 10413972940) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_268_79_41 : statsWU 268 79 41 = (376380, 57644360, 19311820, 10531764300) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_269_79_41 : statsWU 269 79 41 = (378020, 58085520, 19397920, 10650436340) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_270_79_41 : statsWU 270 79 41 = (379660, 58528320, 19484020, 10769992340) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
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

def baseRank_79_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData436
def tailRank_79_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData153
theorem rank_eq_79_42 : buildWUTables 79 42 = (baseRank_79_42, tailRank_79_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_42
private theorem baseStats_79_42 : tailBase 79 42 = (64780, 3581760, 2952820, 214532500) := by decide +kernel
private theorem plateStats_79_42 : tailPlate 79 42 = (1640, 86100) := by decide +kernel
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
theorem groupStats_249_79_42 : statsWU 249 79 42 = (345220, 49573920, 17675920, 8440585540) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_250_79_42 : statsWU 250 79 42 = (346860, 49983920, 17762020, 8543085540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_250_79_42
theorem groupStats_251_79_42 : statsWU 251 79 42 = (348500, 50395560, 17848120, 8646407180) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_251_79_42
theorem groupStats_252_79_42 : statsWU 252 79 42 = (350140, 50808840, 17934220, 8750553740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_79_42
theorem groupStats_253_79_42 : statsWU 253 79 42 = (351780, 51223760, 18020320, 8855528500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_79_42
theorem groupStats_254_79_42 : statsWU 254 79 42 = (353420, 51640320, 18106420, 8961334740) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_255_79_42 : statsWU 255 79 42 = (355060, 52058520, 18192520, 9067975740) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_256_79_42 : statsWU 256 79 42 = (356700, 52478360, 18278620, 9175454780) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_79_42
theorem groupStats_257_79_42 : statsWU 257 79 42 = (358340, 52899840, 18364720, 9283775140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_79_42
theorem groupStats_258_79_42 : statsWU 258 79 42 = (359980, 53322960, 18450820, 9392940100) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_79_42
theorem groupStats_259_79_42 : statsWU 259 79 42 = (361620, 53747720, 18536920, 9502952940) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_260_79_42 : statsWU 260 79 42 = (363260, 54174120, 18623020, 9613816940) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_262_79_42 : statsWU 262 79 42 = (366540, 55031840, 18795220, 9838111540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_79_42
theorem groupStats_263_79_42 : statsWU 263 79 42 = (368180, 55463160, 18881320, 9951548700) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_79_42
theorem groupStats_264_79_42 : statsWU 264 79 42 = (369820, 55896120, 18967420, 10065850140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_79_42
theorem groupStats_265_79_42 : statsWU 265 79 42 = (371460, 56330720, 19053520, 10181019140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_79_42
theorem groupStats_266_79_42 : statsWU 266 79 42 = (373100, 56766960, 19139620, 10297058980) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_267_79_42 : statsWU 267 79 42 = (374740, 57204840, 19225720, 10413972940) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_268_79_42 : statsWU 268 79 42 = (376380, 57644360, 19311820, 10531764300) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_269_79_42 : statsWU 269 79 42 = (378020, 58085520, 19397920, 10650436340) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_270_79_42 : statsWU 270 79 42 = (379660, 58528320, 19484020, 10769992340) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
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


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece16

section BundlePiece17

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q17 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_80_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData437
def tailRank_80_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData132
theorem rank_eq_80_36 : buildWUTables 80 36 = (baseRank_80_36, tailRank_80_36) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_80_36
private theorem baseStats_80_36 : tailBase 80 36 = (66600, 3727380, 3054720, 226064820) := by decide +kernel
private theorem plateStats_80_36 : tailPlate 80 36 = (1665, 88134) := by decide +kernel
theorem groupStats_217_80_36 : statsWU 217 80 36 = (296370, 37848225, 15217212, 5657636145) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_217_80_36
theorem groupStats_255_80_36 : statsWU 255 80 36 = (359640, 52811580, 18566304, 9204077820) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_80_36
theorem groupStats_260_80_36 : statsWU 260 80 36 = (367965, 54959430, 19006974, 9758239770) :=
  statsWU_of_cached (by decide) baseStats_80_36 plateStats_80_36 (by decide +kernel)
theorem groupStats_261_80_36 : statsWU 261 80 36 = (369630, 55393995, 19095108, 9871661235) :=
  statsWU_of_cached (by decide) baseStats_80_36 plateStats_80_36 (by decide +kernel)
theorem groupStats_262_80_36 : statsWU 262 80 36 = (371295, 55830225, 19183242, 9985953495) :=
  statsWU_of_cached (by decide) baseStats_80_36 plateStats_80_36 (by decide +kernel)
theorem groupStats_263_80_36 : statsWU 263 80 36 = (372960, 56268120, 19271376, 10101119880) :=
  statsWU_of_cached (by decide) baseStats_80_36 plateStats_80_36 (by decide +kernel)

def baseRank_80_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData438
def tailRank_80_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData139
theorem rank_eq_80_37 : buildWUTables 80 37 = (baseRank_80_37, tailRank_80_37) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_80_37
private theorem baseStats_80_37 : tailBase 80 37 = (66880, 3744026, 3076252, 227092294) := by decide +kernel
private theorem plateStats_80_37 : tailPlate 80 37 = (1672, 88673) := by decide +kernel
theorem groupStats_260_80_37 : statsWU 260 80 37 = (369512, 55191466, 19126065, 9799342454) :=
  statsWU_of_cached (by decide) baseStats_80_37 plateStats_80_37 (by decide +kernel)
theorem groupStats_261_80_37 : statsWU 261 80 37 = (371184, 55627858, 19214738, 9913240766) :=
  statsWU_of_cached (by decide) baseStats_80_37 plateStats_80_37 (by decide +kernel)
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
theorem groupStats_275_80_37 : statsWU 275 80 37 = (394592, 61912906, 20456160, 11601156534) :=
  statsWU_of_cached (by decide) baseStats_80_37 plateStats_80_37 (by decide +kernel)
theorem groupStats_276_80_37 : statsWU 276 80 37 = (396264, 62374378, 20544833, 11728522806) :=
  statsWU_of_cached (by decide) baseStats_80_37 plateStats_80_37 (by decide +kernel)
theorem groupStats_277_80_37 : statsWU 277 80 37 = (397936, 62837522, 20633506, 11856813694) :=
  statsWU_of_cached (by decide) baseStats_80_37 plateStats_80_37 (by decide +kernel)
theorem groupStats_278_80_37 : statsWU 278 80 37 = (399608, 63302338, 20722179, 11986032542) :=
  statsWU_of_cached (by decide) baseStats_80_37 plateStats_80_37 (by decide +kernel)
theorem groupStats_280_80_37 : statsWU 280 80 37 = (402952, 64236986, 20899525, 12247267494) :=
  statsWU_of_cached (by decide) baseStats_80_37 plateStats_80_37 (by decide +kernel)
theorem groupStats_281_80_37 : statsWU 281 80 37 = (404624, 64706818, 20988198, 12379290286) :=
  statsWU_of_cached (by decide) baseStats_80_37 plateStats_80_37 (by decide +kernel)

def baseRank_80_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData439
def tailRank_80_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData147
theorem rank_eq_80_38 : buildWUTables 80 38 = (baseRank_80_38, tailRank_80_38) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_80_38
private theorem baseStats_80_38 : tailBase 80 38 = (67080, 3755921, 3091842, 227826599) := by decide +kernel
private theorem plateStats_80_38 : tailPlate 80 38 = (1677, 89063) := by decide +kernel
theorem groupStats_243_80_38 : statsWU 243 80 38 = (342108, 48172943, 17698174, 8017582157) :=
  statsWU_of_cached (by decide) baseStats_80_38 plateStats_80_38 (by decide +kernel)
theorem groupStats_244_80_38 : statsWU 244 80 38 = (343785, 48582131, 17787237, 8117424029) :=
  statsWU_of_cached (by decide) baseStats_80_38 plateStats_80_38 (by decide +kernel)
theorem groupStats_249_80_38 : statsWU 249 80 38 = (352170, 50653226, 18232552, 8629001264) :=
  statsWU_of_cached (by decide) baseStats_80_38 plateStats_80_38 (by decide +kernel)
theorem groupStats_250_80_38 : statsWU 250 80 38 = (353847, 51072476, 18321615, 8733813764) :=
  statsWU_of_cached (by decide) baseStats_80_38 plateStats_80_38 (by decide +kernel)
theorem groupStats_251_80_38 : statsWU 251 80 38 = (355524, 51493403, 18410678, 8839466441) :=
  statsWU_of_cached (by decide) baseStats_80_38 plateStats_80_38 (by decide +kernel)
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
theorem groupStats_274_80_38 : statsWU 274 80 38 = (394095, 61637576, 20459127, 11509081064) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_80_38
theorem groupStats_275_80_38 : statsWU 275 80 38 = (395772, 62098751, 20548190, 11635904189) :=
  statsWU_of_cached (by decide) baseStats_80_38 plateStats_80_38 (by decide +kernel)
theorem groupStats_276_80_38 : statsWU 276 80 38 = (397449, 62561603, 20637253, 11763651341) :=
  statsWU_of_cached (by decide) baseStats_80_38 plateStats_80_38 (by decide +kernel)
theorem groupStats_277_80_38 : statsWU 277 80 38 = (399126, 63026132, 20726316, 11892325874) :=
  statsWU_of_cached (by decide) baseStats_80_38 plateStats_80_38 (by decide +kernel)
theorem groupStats_278_80_38 : statsWU 278 80 38 = (400803, 63492338, 20815379, 12021931142) :=
  statsWU_of_cached (by decide) baseStats_80_38 plateStats_80_38 (by decide +kernel)
theorem groupStats_280_80_38 : statsWU 280 80 38 = (404157, 64429781, 20993505, 12283947299) :=
  statsWU_of_cached (by decide) baseStats_80_38 plateStats_80_38 (by decide +kernel)
theorem groupStats_281_80_38 : statsWU 281 80 38 = (405834, 64901018, 21082568, 12416364896) :=
  statsWU_of_cached (by decide) baseStats_80_38 plateStats_80_38 (by decide +kernel)

def baseRank_80_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData440
def tailRank_80_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData154
theorem rank_eq_80_39 : buildWUTables 80 39 = (baseRank_80_39, tailRank_80_39) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_80_39
private theorem baseStats_80_39 : tailBase 80 39 = (67200, 3763060, 3101320, 228267340) := by decide +kernel
private theorem plateStats_80_39 : tailPlate 80 39 = (1680, 89300) := by decide +kernel
theorem groupStats_243_80_39 : statsWU 243 80 39 = (342720, 48259540, 17746520, 8031958060) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_80_39
theorem groupStats_244_80_39 : statsWU 244 80 39 = (344400, 48669460, 17835820, 8131978540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_244_80_39
theorem groupStats_245_80_39 : statsWU 245 80 39 = (346080, 49081060, 17925120, 8232820540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_245_80_39
theorem groupStats_246_80_39 : statsWU 246 80 39 = (347760, 49494340, 18014420, 8334487420) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_247_80_39 : statsWU 247 80 39 = (349440, 49909300, 18103720, 8436982540) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_248_80_39 : statsWU 248 80 39 = (351120, 50325940, 18193020, 8540309260) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_249_80_39 : statsWU 249 80 39 = (352800, 50744260, 18282320, 8644470940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_249_80_39
theorem groupStats_250_80_39 : statsWU 250 80 39 = (354480, 51164260, 18371620, 8749470940) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_251_80_39 : statsWU 251 80 39 = (356160, 51585940, 18460920, 8855312620) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_252_80_39 : statsWU 252 80 39 = (357840, 52009300, 18550220, 8961999340) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_253_80_39 : statsWU 253 80 39 = (359520, 52434340, 18639520, 9069534460) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_255_80_39 : statsWU 255 80 39 = (362880, 53289460, 18818120, 9287163340) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_256_80_39 : statsWU 256 80 39 = (364560, 53719540, 18907420, 9397263820) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_257_80_39 : statsWU 257 80 39 = (366240, 54151300, 18996720, 9508226140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_80_39
theorem groupStats_258_80_39 : statsWU 258 80 39 = (367920, 54584740, 19086020, 9620053660) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_258_80_39
theorem groupStats_259_80_39 : statsWU 259 80 39 = (369600, 55019860, 19175320, 9732749740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_80_39
theorem groupStats_260_80_39 : statsWU 260 80 39 = (371280, 55456660, 19264620, 9846317740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_80_39
theorem groupStats_261_80_39 : statsWU 261 80 39 = (372960, 55895140, 19353920, 9960761020) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_80_39
theorem groupStats_262_80_39 : statsWU 262 80 39 = (374640, 56335300, 19443220, 10076082940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_80_39
theorem groupStats_263_80_39 : statsWU 263 80 39 = (376320, 56777140, 19532520, 10192286860) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_264_80_39 : statsWU 264 80 39 = (378000, 57220660, 19621820, 10309376140) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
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
theorem groupStats_276_80_39 : statsWU 276 80 39 = (398160, 62673940, 20693420, 11784728620) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_277_80_39 : statsWU 277 80 39 = (399840, 63139300, 20782720, 11913633340) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_278_80_39 : statsWU 278 80 39 = (401520, 63606340, 20872020, 12043470460) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_279_80_39 : statsWU 279 80 39 = (403200, 64075060, 20961320, 12174243340) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_280_80_39 : statsWU 280 80 39 = (404880, 64545460, 21050620, 12305955340) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_281_80_39 : statsWU 281 80 39 = (406560, 65017540, 21139920, 12438609820) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_288_80_39 : statsWU 288 80 39 = (418320, 68369140, 21765020, 13393862860) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)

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
theorem groupStats_245_80_40 : statsWU 245 80 40 = (346286, 49110415, 17941600, 8237732095) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_246_80_40 : statsWU 246 80 40 = (347967, 49523941, 18030980, 8339459491) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_247_80_40 : statsWU 247 80 40 = (349648, 49939148, 18120360, 8442015620) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_247_80_40
theorem groupStats_248_80_40 : statsWU 248 80 40 = (351329, 50356036, 18209740, 8545403844) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_249_80_40 : statsWU 249 80 40 = (353010, 50774605, 18299120, 8649627525) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_250_80_40 : statsWU 250 80 40 = (354691, 51194855, 18388500, 8754690025) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_251_80_40 : statsWU 251 80 40 = (356372, 51616786, 18477880, 8860594706) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_252_80_40 : statsWU 252 80 40 = (358053, 52040398, 18567260, 8967344930) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_253_80_40 : statsWU 253 80 40 = (359734, 52465691, 18656640, 9074944059) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_255_80_40 : statsWU 255 80 40 = (363096, 53321320, 18835400, 9292702480) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_256_80_40 : statsWU 256 80 40 = (364777, 53751656, 18924780, 9402868496) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_256_80_40
theorem groupStats_257_80_40 : statsWU 257 80 40 = (366458, 54183673, 19014160, 9513896865) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_80_40
theorem groupStats_259_80_40 : statsWU 259 80 40 = (369820, 55052750, 19192920, 9738554110) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_80_40
theorem groupStats_260_80_40 : statsWU 260 80 40 = (371501, 55489810, 19282300, 9852189710) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_80_40
theorem groupStats_262_80_40 : statsWU 262 80 40 = (374863, 56368973, 19461060, 10082091675) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_80_40
theorem groupStats_263_80_40 : statsWU 263 80 40 = (376544, 56811076, 19550440, 10198364764) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_80_40
theorem groupStats_264_80_40 : statsWU 264 80 40 = (378225, 57254860, 19639820, 10315523740) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_265_80_40 : statsWU 265 80 40 = (379906, 57700325, 19729200, 10433571965) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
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
theorem groupStats_275_80_40 : statsWU 275 80 40 = (396716, 62247430, 20623000, 11663702550) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_276_80_40 : statsWU 276 80 40 = (398397, 62711386, 20712380, 11791754406) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_277_80_40 : statsWU 277 80 40 = (400078, 63177023, 20801760, 11920735855) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_278_80_40 : statsWU 278 80 40 = (401759, 63644341, 20891140, 12050650259) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_279_80_40 : statsWU 279 80 40 = (403440, 64113340, 20980520, 12181500980) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_280_80_40 : statsWU 280 80 40 = (405121, 64584020, 21069900, 12313291380) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_281_80_40 : statsWU 281 80 40 = (406802, 65056381, 21159280, 12446024821) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece17

section BundlePiece18

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q18 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_80_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData441
def tailRank_80_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData160
theorem rank_eq_80_41 : buildWUTables 80 41 = (baseRank_80_41, tailRank_80_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_80_41
private theorem baseStats_80_41 : tailBase 80 41 = (67240, 3765440, 3104520, 228414280) := by decide +kernel
private theorem plateStats_80_41 : tailPlate 80 41 = (1681, 89380) := by decide +kernel
theorem groupStats_230_80_41 : statsWU 230 80 41 = (321071, 43109245, 16600900, 6808982955) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_242_80_41 : statsWU 242 80 41 = (341243, 47879923, 17673460, 7937488685) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_243_80_41 : statsWU 243 80 41 = (342924, 48288406, 17762840, 8036750054) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_80_41
theorem groupStats_244_80_41 : statsWU 244 80 41 = (344605, 48698570, 17852220, 8136830070) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_244_80_41
theorem groupStats_245_80_41 : statsWU 245 80 41 = (346286, 49110415, 17941600, 8237732095) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_246_80_41 : statsWU 246 80 41 = (347967, 49523941, 18030980, 8339459491) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_80_41
theorem groupStats_247_80_41 : statsWU 247 80 41 = (349648, 49939148, 18120360, 8442015620) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_248_80_41 : statsWU 248 80 41 = (351329, 50356036, 18209740, 8545403844) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_249_80_41 : statsWU 249 80 41 = (353010, 50774605, 18299120, 8649627525) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_251_80_41 : statsWU 251 80 41 = (356372, 51616786, 18477880, 8860594706) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_252_80_41 : statsWU 252 80 41 = (358053, 52040398, 18567260, 8967344930) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_253_80_41 : statsWU 253 80 41 = (359734, 52465691, 18656640, 9074944059) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_255_80_41 : statsWU 255 80 41 = (363096, 53321320, 18835400, 9292702480) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_256_80_41 : statsWU 256 80 41 = (364777, 53751656, 18924780, 9402868496) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_80_41
theorem groupStats_257_80_41 : statsWU 257 80 41 = (366458, 54183673, 19014160, 9513896865) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_80_41
theorem groupStats_259_80_41 : statsWU 259 80 41 = (369820, 55052750, 19192920, 9738554110) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_80_41
theorem groupStats_260_80_41 : statsWU 260 80 41 = (371501, 55489810, 19282300, 9852189710) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_80_41
theorem groupStats_262_80_41 : statsWU 262 80 41 = (374863, 56368973, 19461060, 10082091675) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_262_80_41
theorem groupStats_264_80_41 : statsWU 264 80 41 = (378225, 57254860, 19639820, 10315523740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_80_41
theorem groupStats_265_80_41 : statsWU 265 80 41 = (379906, 57700325, 19729200, 10433571965) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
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
theorem groupStats_274_80_41 : statsWU 274 80 41 = (395035, 61785155, 20533620, 11536576925) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_275_80_41 : statsWU 275 80 41 = (396716, 62247430, 20623000, 11663702550) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_276_80_41 : statsWU 276 80 41 = (398397, 62711386, 20712380, 11791754406) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_277_80_41 : statsWU 277 80 41 = (400078, 63177023, 20801760, 11920735855) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_278_80_41 : statsWU 278 80 41 = (401759, 63644341, 20891140, 12050650259) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_279_80_41 : statsWU 279 80 41 = (403440, 64113340, 20980520, 12181500980) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_280_80_41 : statsWU 280 80 41 = (405121, 64584020, 21069900, 12313291380) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_281_80_41 : statsWU 281 80 41 = (406802, 65056381, 21159280, 12446024821) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)

def baseRank_80_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData441
def tailRank_80_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData160
theorem rank_eq_80_42 : buildWUTables 80 42 = (baseRank_80_42, tailRank_80_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_80_42
private theorem baseStats_80_42 : tailBase 80 42 = (67240, 3765440, 3104520, 228414280) := by decide +kernel
private theorem plateStats_80_42 : tailPlate 80 42 = (1681, 89380) := by decide +kernel
theorem groupStats_230_80_42 : statsWU 230 80 42 = (321071, 43109245, 16600900, 6808982955) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_242_80_42 : statsWU 242 80 42 = (341243, 47879923, 17673460, 7937488685) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_243_80_42 : statsWU 243 80 42 = (342924, 48288406, 17762840, 8036750054) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_80_42
theorem groupStats_244_80_42 : statsWU 244 80 42 = (344605, 48698570, 17852220, 8136830070) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_244_80_42
theorem groupStats_246_80_42 : statsWU 246 80 42 = (347967, 49523941, 18030980, 8339459491) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_80_42
theorem groupStats_247_80_42 : statsWU 247 80 42 = (349648, 49939148, 18120360, 8442015620) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_248_80_42 : statsWU 248 80 42 = (351329, 50356036, 18209740, 8545403844) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_248_80_42
theorem groupStats_249_80_42 : statsWU 249 80 42 = (353010, 50774605, 18299120, 8649627525) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_251_80_42 : statsWU 251 80 42 = (356372, 51616786, 18477880, 8860594706) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_252_80_42 : statsWU 252 80 42 = (358053, 52040398, 18567260, 8967344930) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_253_80_42 : statsWU 253 80 42 = (359734, 52465691, 18656640, 9074944059) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_255_80_42 : statsWU 255 80 42 = (363096, 53321320, 18835400, 9292702480) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_80_42
theorem groupStats_256_80_42 : statsWU 256 80 42 = (364777, 53751656, 18924780, 9402868496) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_80_42
theorem groupStats_257_80_42 : statsWU 257 80 42 = (366458, 54183673, 19014160, 9513896865) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_80_42
theorem groupStats_259_80_42 : statsWU 259 80 42 = (369820, 55052750, 19192920, 9738554110) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_80_42
theorem groupStats_260_80_42 : statsWU 260 80 42 = (371501, 55489810, 19282300, 9852189710) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_80_42
theorem groupStats_261_80_42 : statsWU 261 80 42 = (373182, 55928551, 19371680, 9966701111) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_80_42
theorem groupStats_262_80_42 : statsWU 262 80 42 = (374863, 56368973, 19461060, 10082091675) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_262_80_42
theorem groupStats_264_80_42 : statsWU 264 80 42 = (378225, 57254860, 19639820, 10315523740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_80_42
theorem groupStats_265_80_42 : statsWU 265 80 42 = (379906, 57700325, 19729200, 10433571965) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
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
theorem groupStats_274_80_42 : statsWU 274 80 42 = (395035, 61785155, 20533620, 11536576925) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_275_80_42 : statsWU 275 80 42 = (396716, 62247430, 20623000, 11663702550) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_276_80_42 : statsWU 276 80 42 = (398397, 62711386, 20712380, 11791754406) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_277_80_42 : statsWU 277 80 42 = (400078, 63177023, 20801760, 11920735855) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_278_80_42 : statsWU 278 80 42 = (401759, 63644341, 20891140, 12050650259) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_279_80_42 : statsWU 279 80 42 = (403440, 64113340, 20980520, 12181500980) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_280_80_42 : statsWU 280 80 42 = (405121, 64584020, 21069900, 12313291380) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_281_80_42 : statsWU 281 80 42 = (406802, 65056381, 21159280, 12446024821) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)

def baseRank_80_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData441
def tailRank_80_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData160
theorem rank_eq_80_43 : buildWUTables 80 43 = (baseRank_80_43, tailRank_80_43) := by decide +kernel
private theorem baseStats_80_43 : tailBase 80 43 = (67240, 3765440, 3104520, 228414280) := by decide +kernel
private theorem plateStats_80_43 : tailPlate 80 43 = (1681, 89380) := by decide +kernel
theorem groupStats_230_80_43 : statsWU 230 80 43 = (321071, 43109245, 16600900, 6808982955) :=
  statsWU_of_cached (by decide) baseStats_80_43 plateStats_80_43 (by decide +kernel)

def baseRank_81_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData442
def tailRank_81_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData140
theorem rank_eq_81_37 : buildWUTables 81 37 = (baseRank_81_37, tailRank_81_37) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_81_37
private theorem baseStats_81_37 : tailBase 81 37 = (69255, 3925590, 3221868, 241098600) := by decide +kernel
private theorem plateStats_81_37 : tailPlate 81 37 = (1710, 91751) := by decide +kernel
theorem groupStats_243_81_37 : statsWU 243 81 37 = (347985, 49079850, 18177281, 8173196940) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_266_81_37 : statsWU 266 81 37 = (387315, 59109000, 20287554, 10732360710) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_81_37
theorem groupStats_267_81_37 : statsWU 267 81 37 = (389025, 59565570, 20379305, 10854264900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_81_37
theorem groupStats_270_81_37 : statsWU 270 81 37 = (394155, 60945540, 20654558, 11225480250) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_271_81_37 : statsWU 271 81 37 = (395865, 61408950, 20746309, 11351064360) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_272_81_37 : statsWU 272 81 37 = (397575, 61874070, 20838060, 11477577000) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_274_81_37 : statsWU 274 81 37 = (400995, 62809440, 21021562, 11733401550) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_276_81_37 : statsWU 276 81 37 = (404415, 63751650, 21205064, 11992981260) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_277_81_37 : statsWU 277 81 37 = (406125, 64225320, 21296815, 12124187850) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_278_81_37 : statsWU 278 81 37 = (407835, 64700700, 21388566, 12256343490) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_279_81_37 : statsWU 279 81 37 = (409545, 65177790, 21480317, 12389451600) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_280_81_37 : statsWU 280 81 37 = (411255, 65656590, 21572068, 12523515600) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_281_81_37 : statsWU 281 81 37 = (412965, 66137100, 21663819, 12658538910) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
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
private theorem baseStats_81_38 : tailBase 81 38 = (69498, 3940222, 3240926, 242013200) := by decide +kernel
private theorem plateStats_81_38 : tailPlate 81 38 = (1716, 92222) := by decide +kernel
theorem groupStats_237_81_38 : statsWU 237 81 38 = (338910, 46776730, 17719780, 7606390220) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_237_81_38
theorem groupStats_238_81_38 : statsWU 238 81 38 = (340626, 47185138, 17812002, 7703591324) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_240_81_38 : statsWU 240 81 38 = (344058, 48007102, 17996446, 7900452560) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_241_81_38 : statsWU 241 81 38 = (345774, 48420658, 18088668, 8000119556) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_243_81_38 : statsWU 243 81 38 = (349206, 49252918, 18273112, 8201943464) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_244_81_38 : statsWU 244 81 38 = (350922, 49671622, 18365334, 8304107240) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_248_81_38 : statsWU 248 81 38 = (357786, 51363598, 18734222, 8721187904) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_265_81_38 : statsWU 265 81 38 = (386958, 58860802, 20301996, 10648669460) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_81_38
theorem groupStats_266_81_38 : statsWU 266 81 38 = (388674, 59317258, 20394218, 10770086756) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_81_38
theorem groupStats_267_81_38 : statsWU 267 81 38 = (390390, 59775430, 20486440, 10892418680) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_81_38
theorem groupStats_269_81_38 : statsWU 269 81 38 = (393822, 60696922, 20670884, 11139840140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_81_38
theorem groupStats_270_81_38 : statsWU 270 81 38 = (395538, 61160242, 20763106, 11264936540) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_271_81_38 : statsWU 271 81 38 = (397254, 61625278, 20855328, 11390961296) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_272_81_38 : statsWU 272 81 38 = (398970, 62092030, 20947550, 11517917840) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_274_81_38 : statsWU 274 81 38 = (402402, 63030682, 21131994, 11774640020) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_277_81_38 : statsWU 277 81 38 = (407550, 64451530, 21408660, 12166797500) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_278_81_38 : statsWU 278 81 38 = (409266, 64928578, 21500882, 12299416844) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_279_81_38 : statsWU 279 81 38 = (410982, 65407342, 21593104, 12432992000) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_280_81_38 : statsWU 280 81 38 = (412698, 65887822, 21685326, 12567526400) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_292_81_38 : statsWU 292 81 38 = (433290, 71787430, 22791990, 14258009480) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_81_38
theorem groupStats_293_81_38 : statsWU 293 81 38 = (435006, 72290218, 22884212, 14405326364) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_293_81_38


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece18

section BundlePiece19

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q19 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_81_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData444
def tailRank_81_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData155
theorem rank_eq_81_39 : buildWUTables 81 39 = (baseRank_81_39, tailRank_81_39) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_81_39
private theorem baseStats_81_39 : tailBase 81 39 = (69660, 3949980, 3253800, 242623200) := by decide +kernel
private theorem plateStats_81_39 : tailPlate 81 39 = (1720, 92540) := by decide +kernel
theorem groupStats_237_81_39 : statsWU 237 81 39 = (339700, 46886340, 17782580, 7624166600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_237_81_39
theorem groupStats_243_81_39 : statsWU 243 81 39 = (350020, 49368300, 18337820, 8221108080) :=
  statsWU_of_cached (by decide) baseStats_81_39 plateStats_81_39 (by decide +kernel)
theorem groupStats_265_81_39 : statsWU 265 81 39 = (387860, 58998580, 20373700, 10673537400) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_81_39
theorem groupStats_266_81_39 : statsWU 266 81 39 = (389580, 59456100, 20466240, 10795237720) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_81_39
theorem groupStats_269_81_39 : statsWU 269 81 39 = (394740, 60838980, 20743860, 11165853000) :=
  statsWU_of_cached (by decide) baseStats_81_39 plateStats_81_39 (by decide +kernel)
theorem groupStats_270_81_39 : statsWU 270 81 39 = (396460, 61303380, 20836400, 11291241000) :=
  statsWU_of_cached (by decide) baseStats_81_39 plateStats_81_39 (by decide +kernel)
theorem groupStats_271_81_39 : statsWU 271 81 39 = (398180, 61769500, 20928940, 11417559520) :=
  statsWU_of_cached (by decide) baseStats_81_39 plateStats_81_39 (by decide +kernel)
theorem groupStats_272_81_39 : statsWU 272 81 39 = (399900, 62237340, 21021480, 11544812000) :=
  statsWU_of_cached (by decide) baseStats_81_39 plateStats_81_39 (by decide +kernel)
theorem groupStats_274_81_39 : statsWU 274 81 39 = (403340, 63178180, 21206560, 11802132600) :=
  statsWU_of_cached (by decide) baseStats_81_39 plateStats_81_39 (by decide +kernel)
theorem groupStats_276_81_39 : statsWU 276 81 39 = (406780, 64125900, 21391640, 12063230320) :=
  statsWU_of_cached (by decide) baseStats_81_39 plateStats_81_39 (by decide +kernel)
theorem groupStats_277_81_39 : statsWU 277 81 39 = (408500, 64602340, 21484180, 12195204200) :=
  statsWU_of_cached (by decide) baseStats_81_39 plateStats_81_39 (by decide +kernel)
theorem groupStats_278_81_39 : statsWU 278 81 39 = (410220, 65080500, 21576720, 12328132680) :=
  statsWU_of_cached (by decide) baseStats_81_39 plateStats_81_39 (by decide +kernel)
theorem groupStats_279_81_39 : statsWU 279 81 39 = (411940, 65560380, 21669260, 12462019200) :=
  statsWU_of_cached (by decide) baseStats_81_39 plateStats_81_39 (by decide +kernel)
theorem groupStats_291_81_39 : statsWU 291 81 39 = (432580, 71453100, 22779740, 14144636720) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_81_39
theorem groupStats_292_81_39 : statsWU 292 81 39 = (434300, 71955340, 22872280, 14291290800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_81_39

def baseRank_81_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData445
def tailRank_81_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData161
theorem rank_eq_81_40 : buildWUTables 81 40 = (baseRank_81_40, tailRank_81_40) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_81_40
private theorem baseStats_81_40 : tailBase 81 40 = (69741, 3954860, 3260320, 242928280) := by decide +kernel
private theorem plateStats_81_40 : tailPlate 81 40 = (1722, 92701) := by decide +kernel
theorem groupStats_237_81_40 : statsWU 237 81 40 = (340095, 46941146, 17814377, 7633054870) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_237_81_40
theorem groupStats_239_81_40 : statsWU 239 81 40 = (343539, 47762540, 17999779, 7828958200) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_243_81_40 : statsWU 243 81 40 = (350427, 49425992, 18370583, 8230690468) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_81_40
theorem groupStats_244_81_40 : statsWU 244 81 40 = (352149, 49846160, 18463284, 8333211460) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_249_81_40 : statsWU 249 81 40 = (360759, 51972830, 18926789, 8858516170) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_251_81_40 : statsWU 251 81 40 = (364203, 52835552, 19112191, 9074628892) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_252_81_40 : statsWU 252 81 40 = (365925, 53269496, 19204892, 9183982780) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_253_81_40 : statsWU 253 81 40 = (367647, 53705162, 19297593, 9294206278) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_254_81_40 : statsWU 254 81 40 = (369369, 54142550, 19390294, 9405302830) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_255_81_40 : statsWU 255 81 40 = (371091, 54581660, 19482995, 9517275880) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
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
theorem groupStats_271_81_40 : statsWU 271 81 40 = (398643, 61841612, 20966211, 11430858712) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_272_81_40 : statsWU 272 81 40 = (400365, 62309996, 21058912, 11558259160) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_273_81_40 : statsWU 273 81 40 = (402087, 62780102, 21151613, 11686598098) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_274_81_40 : statsWU 274 81 40 = (403809, 63251930, 21244314, 11815878970) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_275_81_40 : statsWU 275 81 40 = (405531, 63725480, 21337015, 11946105220) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_276_81_40 : statsWU 276 81 40 = (407253, 64200752, 21429716, 12077280292) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_277_81_40 : statsWU 277 81 40 = (408975, 64677746, 21522417, 12209407630) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_81_40
theorem groupStats_278_81_40 : statsWU 278 81 40 = (410697, 65156462, 21615118, 12342490678) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_279_81_40 : statsWU 279 81 40 = (412419, 65636900, 21707819, 12476532880) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_291_81_40 : statsWU 291 81 40 = (433083, 71536472, 22820231, 14161106932) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_81_40

def baseRank_81_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData445
def tailRank_81_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData161
theorem rank_eq_81_41 : buildWUTables 81 41 = (baseRank_81_41, tailRank_81_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_81_41
private theorem baseStats_81_41 : tailBase 81 41 = (69741, 3954860, 3260320, 242928280) := by decide +kernel
private theorem plateStats_81_41 : tailPlate 81 41 = (1722, 92701) := by decide +kernel
theorem groupStats_237_81_41 : statsWU 237 81 41 = (340095, 46941146, 17814377, 7633054870) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_237_81_41
theorem groupStats_238_81_41 : statsWU 238 81 41 = (341817, 47350982, 17907078, 7730595838) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_239_81_41 : statsWU 239 81 41 = (343539, 47762540, 17999779, 7828958200) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_243_81_41 : statsWU 243 81 41 = (350427, 49425992, 18370583, 8230690468) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_81_41
theorem groupStats_244_81_41 : statsWU 244 81 41 = (352149, 49846160, 18463284, 8333211460) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_249_81_41 : statsWU 249 81 41 = (360759, 51972830, 18926789, 8858516170) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_250_81_41 : statsWU 250 81 41 = (362481, 52403330, 19019490, 8966141170) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_251_81_41 : statsWU 251 81 41 = (364203, 52835552, 19112191, 9074628892) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_252_81_41 : statsWU 252 81 41 = (365925, 53269496, 19204892, 9183982780) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_253_81_41 : statsWU 253 81 41 = (367647, 53705162, 19297593, 9294206278) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_254_81_41 : statsWU 254 81 41 = (369369, 54142550, 19390294, 9405302830) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_255_81_41 : statsWU 255 81 41 = (371091, 54581660, 19482995, 9517275880) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_256_81_41 : statsWU 256 81 41 = (372813, 55022492, 19575696, 9630128872) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_81_41
theorem groupStats_257_81_41 : statsWU 257 81 41 = (374535, 55465046, 19668397, 9743865250) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_81_41
theorem groupStats_258_81_41 : statsWU 258 81 41 = (376257, 55909322, 19761098, 9858488458) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_81_41
theorem groupStats_259_81_41 : statsWU 259 81 41 = (377979, 56355320, 19853799, 9974001940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_81_41
theorem groupStats_260_81_41 : statsWU 260 81 41 = (379701, 56803040, 19946500, 10090409140) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_261_81_41 : statsWU 261 81 41 = (381423, 57252482, 20039201, 10207713502) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_81_41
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
theorem groupStats_270_81_41 : statsWU 270 81 41 = (396921, 61374950, 20873510, 11304393310) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_271_81_41 : statsWU 271 81 41 = (398643, 61841612, 20966211, 11430858712) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_272_81_41 : statsWU 272 81 41 = (400365, 62309996, 21058912, 11558259160) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_273_81_41 : statsWU 273 81 41 = (402087, 62780102, 21151613, 11686598098) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_274_81_41 : statsWU 274 81 41 = (403809, 63251930, 21244314, 11815878970) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_275_81_41 : statsWU 275 81 41 = (405531, 63725480, 21337015, 11946105220) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_276_81_41 : statsWU 276 81 41 = (407253, 64200752, 21429716, 12077280292) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_81_41
theorem groupStats_277_81_41 : statsWU 277 81 41 = (408975, 64677746, 21522417, 12209407630) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_278_81_41 : statsWU 278 81 41 = (410697, 65156462, 21615118, 12342490678) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_279_81_41 : statsWU 279 81 41 = (412419, 65636900, 21707819, 12476532880) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_280_81_41 : statsWU 280 81 41 = (414141, 66119060, 21800520, 12611537680) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_81_41

def baseRank_81_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData445
def tailRank_81_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData161
theorem rank_eq_81_42 : buildWUTables 81 42 = (baseRank_81_42, tailRank_81_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_81_42
private theorem baseStats_81_42 : tailBase 81 42 = (69741, 3954860, 3260320, 242928280) := by decide +kernel
private theorem plateStats_81_42 : tailPlate 81 42 = (1722, 92701) := by decide +kernel
theorem groupStats_237_81_42 : statsWU 237 81 42 = (340095, 46941146, 17814377, 7633054870) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_238_81_42 : statsWU 238 81 42 = (341817, 47350982, 17907078, 7730595838) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_244_81_42 : statsWU 244 81 42 = (352149, 49846160, 18463284, 8333211460) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_249_81_42 : statsWU 249 81 42 = (360759, 51972830, 18926789, 8858516170) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_250_81_42 : statsWU 250 81 42 = (362481, 52403330, 19019490, 8966141170) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_251_81_42 : statsWU 251 81 42 = (364203, 52835552, 19112191, 9074628892) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_252_81_42 : statsWU 252 81 42 = (365925, 53269496, 19204892, 9183982780) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_253_81_42 : statsWU 253 81 42 = (367647, 53705162, 19297593, 9294206278) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_254_81_42 : statsWU 254 81 42 = (369369, 54142550, 19390294, 9405302830) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_255_81_42 : statsWU 255 81 42 = (371091, 54581660, 19482995, 9517275880) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_256_81_42 : statsWU 256 81 42 = (372813, 55022492, 19575696, 9630128872) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_81_42
theorem groupStats_257_81_42 : statsWU 257 81 42 = (374535, 55465046, 19668397, 9743865250) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_81_42
theorem groupStats_258_81_42 : statsWU 258 81 42 = (376257, 55909322, 19761098, 9858488458) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_81_42
theorem groupStats_259_81_42 : statsWU 259 81 42 = (377979, 56355320, 19853799, 9974001940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_81_42
theorem groupStats_260_81_42 : statsWU 260 81 42 = (379701, 56803040, 19946500, 10090409140) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_261_81_42 : statsWU 261 81 42 = (381423, 57252482, 20039201, 10207713502) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_81_42
theorem groupStats_262_81_42 : statsWU 262 81 42 = (383145, 57703646, 20131902, 10325918470) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_81_42
theorem groupStats_263_81_42 : statsWU 263 81 42 = (384867, 58156532, 20224603, 10445027488) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_81_42
theorem groupStats_264_81_42 : statsWU 264 81 42 = (386589, 58611140, 20317304, 10565044000) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_81_42
theorem groupStats_265_81_42 : statsWU 265 81 42 = (388311, 59067470, 20410005, 10685971450) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_81_42
theorem groupStats_266_81_42 : statsWU 266 81 42 = (390033, 59525522, 20502706, 10807813282) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_81_42
theorem groupStats_267_81_42 : statsWU 267 81 42 = (391755, 59985296, 20595407, 10930572940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_81_42
theorem groupStats_268_81_42 : statsWU 268 81 42 = (393477, 60446792, 20688108, 11054253868) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_81_42
theorem groupStats_269_81_42 : statsWU 269 81 42 = (395199, 60910010, 20780809, 11178859510) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_270_81_42 : statsWU 270 81 42 = (396921, 61374950, 20873510, 11304393310) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_271_81_42 : statsWU 271 81 42 = (398643, 61841612, 20966211, 11430858712) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_272_81_42 : statsWU 272 81 42 = (400365, 62309996, 21058912, 11558259160) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_273_81_42 : statsWU 273 81 42 = (402087, 62780102, 21151613, 11686598098) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_274_81_42 : statsWU 274 81 42 = (403809, 63251930, 21244314, 11815878970) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_275_81_42 : statsWU 275 81 42 = (405531, 63725480, 21337015, 11946105220) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_276_81_42 : statsWU 276 81 42 = (407253, 64200752, 21429716, 12077280292) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_81_42
theorem groupStats_277_81_42 : statsWU 277 81 42 = (408975, 64677746, 21522417, 12209407630) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_278_81_42 : statsWU 278 81 42 = (410697, 65156462, 21615118, 12342490678) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_279_81_42 : statsWU 279 81 42 = (412419, 65636900, 21707819, 12476532880) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_280_81_42 : statsWU 280 81 42 = (414141, 66119060, 21800520, 12611537680) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_81_42

def baseRank_82_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData446
def tailRank_82_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData141
theorem rank_eq_82_37 : buildWUTables 82 37 = (baseRank_82_37, tailRank_82_37) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_82_37
theorem groupStats_239_82_37 : statsWU 239 82 37 = (347852, 48440139, 18360251, 7944820379) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_239_82_37


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece19

section BundlePiece20

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q20 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_82_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData447
def tailRank_82_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData149
theorem rank_eq_82_38 : buildWUTables 82 38 = (baseRank_82_38, tailRank_82_38) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_82_38
private theorem baseStats_82_38 : tailBase 82 38 = (71955, 4130100, 3393910, 256826700) := by decide +kernel
private theorem plateStats_82_38 : tailPlate 82 38 = (1755, 95420) := by decide +kernel
theorem groupStats_234_82_38 : statsWU 234 82 38 = (340470, 46555470, 17993170, 7483818420) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_234_82_38
theorem groupStats_235_82_38 : statsWU 235 82 38 = (342225, 46967895, 18088590, 7580738295) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_235_82_38
theorem groupStats_237_82_38 : statsWU 237 82 38 = (345735, 47798010, 18279430, 7777061370) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_237_82_38
theorem groupStats_238_82_38 : statsWU 238 82 38 = (347490, 48215700, 18374850, 7876471590) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_239_82_38 : statsWU 239 82 38 = (349245, 48635145, 18470270, 7976718945) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_241_82_38 : statsWU 241 82 38 = (352755, 49479300, 18661110, 8179739100) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_244_82_38 : statsWU 244 82 38 = (358020, 50758695, 18947370, 8490635595) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_245_82_38 : statsWU 245 82 38 = (359775, 51188670, 19042790, 8595979470) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_246_82_38 : statsWU 246 82 38 = (361530, 51620400, 19138210, 8702185050) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_259_82_38 : statsWU 259 82 38 = (384345, 57392595, 20378670, 10162869795) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_82_38
theorem groupStats_260_82_38 : statsWU 260 82 38 = (386100, 57848895, 20474090, 10281507795) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_82_38
theorem groupStats_261_82_38 : statsWU 261 82 38 = (387855, 58306950, 20569510, 10401060150) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_82_38
theorem groupStats_262_82_38 : statsWU 262 82 38 = (389610, 58766760, 20664930, 10521530370) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_82_38
theorem groupStats_263_82_38 : statsWU 263 82 38 = (391365, 59228325, 20760350, 10642921965) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_264_82_38 : statsWU 264 82 38 = (393120, 59691645, 20855770, 10765238445) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_266_82_38 : statsWU 266 82 38 = (396630, 60623550, 21046610, 11012660100) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_271_82_38 : statsWU 271 82 38 = (405405, 62984025, 21523710, 11647645425) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_272_82_38 : statsWU 272 82 38 = (407160, 63461385, 21619130, 11777487345) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_279_82_38 : statsWU 279 82 38 = (419445, 66852045, 22287070, 12713358645) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_280_82_38 : statsWU 280 82 38 = (421200, 67343445, 22382490, 12850950645) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_82_38
theorem groupStats_289_82_38 : statsWU 289 82 38 = (436995, 71845020, 23241270, 14134004820) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_82_38
theorem groupStats_290_82_38 : statsWU 290 82 38 = (438750, 72353970, 23336690, 14281600320) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_82_38
theorem groupStats_291_82_38 : statsWU 291 82 38 = (440505, 72864675, 23432110, 14430215475) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_82_38
theorem groupStats_292_82_38 : statsWU 292 82 38 = (442260, 73377135, 23527530, 14579853795) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_293_82_38 : statsWU 293 82 38 = (444015, 73891350, 23622950, 14730518790) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_294_82_38 : statsWU 294 82 38 = (445770, 74407320, 23718370, 14882213970) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)

def baseRank_82_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData448
def tailRank_82_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData156
theorem rank_eq_82_39 : buildWUTables 82 39 = (baseRank_82_39, tailRank_82_39) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_82_39
private theorem baseStats_82_39 : tailBase 82 39 = (72160, 4142600, 3410300, 257617800) := by decide +kernel
private theorem plateStats_82_39 : tailPlate 82 39 = (1760, 95820) := by decide +kernel
theorem groupStats_234_82_39 : statsWU 234 82 39 = (341440, 46688840, 18070760, 7505199240) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_234_82_39
theorem groupStats_235_82_39 : statsWU 235 82 39 = (343200, 47102440, 18166580, 7602395240) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_235_82_39
theorem groupStats_236_82_39 : statsWU 236 82 39 = (344960, 47517800, 18262400, 7700420200) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_237_82_39 : statsWU 237 82 39 = (346720, 47934920, 18358220, 7799277640) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_241_82_39 : statsWU 241 82 39 = (353760, 49621000, 18741500, 8203102600) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_246_82_39 : statsWU 246 82 39 = (362560, 51768200, 19220600, 8727037000) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_259_82_39 : statsWU 259 82 39 = (385440, 57556840, 20466260, 10191883240) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_82_39
theorem groupStats_260_82_39 : statsWU 260 82 39 = (387200, 58014440, 20562080, 10310859240) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_82_39
theorem groupStats_261_82_39 : statsWU 261 82 39 = (388960, 58473800, 20657900, 10430752200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_82_39
theorem groupStats_262_82_39 : statsWU 262 82 39 = (390720, 58934920, 20753720, 10551565640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_82_39
theorem groupStats_263_82_39 : statsWU 263 82 39 = (392480, 59397800, 20849540, 10673303080) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_266_82_39 : statsWU 266 82 39 = (397760, 60797000, 21137000, 11044094600) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_268_82_39 : statsWU 268 82 39 = (401280, 61738600, 21328640, 11295973480) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_271_82_39 : statsWU 271 82 39 = (406560, 63164200, 21616100, 11680889000) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_279_82_39 : statsWU 279 82 39 = (420640, 67043240, 22382660, 12749638440) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_280_82_39 : statsWU 280 82 39 = (422400, 67536040, 22478480, 12887622440) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_285_82_39 : statsWU 285 82 39 = (431200, 70026440, 22957580, 13592423240) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_82_39
theorem groupStats_289_82_39 : statsWU 289 82 39 = (438240, 72050440, 23340860, 14174332040) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_82_39
theorem groupStats_290_82_39 : statsWU 290 82 39 = (440000, 72560840, 23436680, 14322348040) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_82_39
theorem groupStats_291_82_39 : statsWU 291 82 39 = (441760, 73073000, 23532500, 14471386600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_82_39
theorem groupStats_292_82_39 : statsWU 292 82 39 = (443520, 73586920, 23628320, 14621451240) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_293_82_39 : statsWU 293 82 39 = (445280, 74102600, 23724140, 14772545480) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_295_82_39 : statsWU 295 82 39 = (448800, 75139240, 23915780, 15077836840) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)

def baseRank_82_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData449
def tailRank_82_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData162
theorem rank_eq_82_40 : buildWUTables 82 40 = (baseRank_82_40, tailRank_82_40) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_82_40
private theorem baseStats_82_40 : tailBase 82 40 = (72283, 4150102, 3420261, 258092622) := by decide +kernel
private theorem plateStats_82_40 : tailPlate 82 40 = (1763, 96063) := by decide +kernel
theorem groupStats_234_82_40 : statsWU 234 82 40 = (342022, 46768864, 18117900, 7518027894) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_234_82_40
theorem groupStats_235_82_40 : statsWU 235 82 40 = (343785, 47183169, 18213963, 7615389569) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_235_82_40
theorem groupStats_236_82_40 : statsWU 236 82 40 = (345548, 47599237, 18310026, 7713581617) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_236_82_40
theorem groupStats_237_82_40 : statsWU 237 82 40 = (347311, 48017068, 18406089, 7812607564) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_237_82_40
theorem groupStats_241_82_40 : statsWU 241 82 40 = (354363, 49706022, 18790341, 8217120862) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_246_82_40 : statsWU 246 82 40 = (363178, 51856882, 19270656, 8741948332) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_257_82_40 : statsWU 257 82 40 = (382571, 56743918, 20327349, 9973675334) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_82_40
theorem groupStats_258_82_40 : statsWU 258 82 40 = (384334, 57198772, 20423412, 10091027666) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_82_40
theorem groupStats_259_82_40 : statsWU 259 82 40 = (386097, 57655389, 20519475, 10209291469) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_82_40
theorem groupStats_260_82_40 : statsWU 260 82 40 = (387860, 58113769, 20615538, 10328470269) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_82_40
theorem groupStats_261_82_40 : statsWU 261 82 40 = (389623, 58573912, 20711601, 10448567592) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_82_40
theorem groupStats_262_82_40 : statsWU 262 82 40 = (391386, 59035818, 20807664, 10569586964) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_82_40
theorem groupStats_263_82_40 : statsWU 263 82 40 = (393149, 59499487, 20903727, 10691531911) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_82_40
theorem groupStats_264_82_40 : statsWU 264 82 40 = (394912, 59964919, 20999790, 10814405959) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_82_40
theorem groupStats_266_82_40 : statsWU 266 82 40 = (398438, 60901072, 21191916, 11062955462) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_267_82_40 : statsWU 267 82 40 = (400201, 61371793, 21287979, 11188637969) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_268_82_40 : statsWU 268 82 40 = (401964, 61844277, 21384042, 11315263681) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_269_82_40 : statsWU 269 82 40 = (403727, 62318524, 21480105, 11442836124) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_82_40
theorem groupStats_270_82_40 : statsWU 270 82 40 = (405490, 62794534, 21576168, 11571358824) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_82_40
theorem groupStats_271_82_40 : statsWU 271 82 40 = (407253, 63272307, 21672231, 11700835307) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_82_40
theorem groupStats_272_82_40 : statsWU 272 82 40 = (409016, 63751843, 21768294, 11831269099) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_82_40
theorem groupStats_273_82_40 : statsWU 273 82 40 = (410779, 64233142, 21864357, 11962663726) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_82_40
theorem groupStats_274_82_40 : statsWU 274 82 40 = (412542, 64716204, 21960420, 12095022714) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_82_40
theorem groupStats_275_82_40 : statsWU 275 82 40 = (414305, 65201029, 22056483, 12228349589) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_276_82_40 : statsWU 276 82 40 = (416068, 65687617, 22152546, 12362647877) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_277_82_40 : statsWU 277 82 40 = (417831, 66175968, 22248609, 12497921104) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_278_82_40 : statsWU 278 82 40 = (419594, 66666082, 22344672, 12634172796) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_279_82_40 : statsWU 279 82 40 = (421357, 67157959, 22440735, 12771406479) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_280_82_40 : statsWU 280 82 40 = (423120, 67651599, 22536798, 12909625679) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_289_82_40 : statsWU 289 82 40 = (438987, 72173694, 23401365, 14198528534) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_82_40
theorem groupStats_290_82_40 : statsWU 290 82 40 = (440750, 72684964, 23497428, 14346796834) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_82_40
theorem groupStats_291_82_40 : statsWU 291 82 40 = (442513, 73197997, 23593491, 14496089437) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_292_82_40 : statsWU 292 82 40 = (444276, 73712793, 23689554, 14646409869) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)

def baseRank_82_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData450
def tailRank_82_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData170
theorem rank_eq_82_41 : buildWUTables 82 41 = (baseRank_82_41, tailRank_82_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_82_41
private theorem baseStats_82_41 : tailBase 82 41 = (72324, 4152603, 3423623, 258250923) := by decide +kernel
private theorem plateStats_82_41 : tailPlate 82 41 = (1764, 96145) := by decide +kernel
theorem groupStats_234_82_41 : statsWU 234 82 41 = (342216, 46795539, 18133808, 7522304139) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_234_82_41
theorem groupStats_235_82_41 : statsWU 235 82 41 = (343980, 47210079, 18229953, 7619721039) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_235_82_41
theorem groupStats_236_82_41 : statsWU 236 82 41 = (345744, 47626383, 18326098, 7717968783) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_236_82_41
theorem groupStats_237_82_41 : statsWU 237 82 41 = (347508, 48044451, 18422243, 7817050899) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_241_82_41 : statsWU 241 82 41 = (354564, 49734363, 18806823, 8221793643) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_246_82_41 : statsWU 246 82 41 = (363384, 51886443, 19287548, 8746918803) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_251_82_41 : statsWU 251 82 41 = (372204, 54082623, 19768273, 9293785263) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_251_82_41
theorem groupStats_257_82_41 : statsWU 257 82 41 = (382788, 56776251, 20345143, 9979344459) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_82_41
theorem groupStats_258_82_41 : statsWU 258 82 41 = (384552, 57231363, 20441288, 10096763355) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_82_41
theorem groupStats_259_82_41 : statsWU 259 82 41 = (386316, 57688239, 20537433, 10215094239) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_82_41
theorem groupStats_260_82_41 : statsWU 260 82 41 = (388080, 58146879, 20633578, 10334340639) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_82_41
theorem groupStats_261_82_41 : statsWU 261 82 41 = (389844, 58607283, 20729723, 10454506083) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_82_41
theorem groupStats_262_82_41 : statsWU 262 82 41 = (391608, 59069451, 20825868, 10575594099) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_82_41
theorem groupStats_263_82_41 : statsWU 263 82 41 = (393372, 59533383, 20922013, 10697608215) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_82_41
theorem groupStats_264_82_41 : statsWU 264 82 41 = (395136, 59999079, 21018158, 10820551959) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_82_41
theorem groupStats_265_82_41 : statsWU 265 82 41 = (396900, 60466539, 21114303, 10944428859) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_82_41
theorem groupStats_266_82_41 : statsWU 266 82 41 = (398664, 60935763, 21210448, 11069242443) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_268_82_41 : statsWU 268 82 41 = (402192, 61879503, 21402738, 11321693775) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_269_82_41 : statsWU 269 82 41 = (403956, 62354019, 21498883, 11449338579) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_270_82_41 : statsWU 270 82 41 = (405720, 62830299, 21595028, 11577934179) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_82_41
theorem groupStats_271_82_41 : statsWU 271 82 41 = (407484, 63308343, 21691173, 11707484103) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_82_41
theorem groupStats_272_82_41 : statsWU 272 82 41 = (409248, 63788151, 21787318, 11837991879) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_82_41
theorem groupStats_273_82_41 : statsWU 273 82 41 = (411012, 64269723, 21883463, 11969461035) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_82_41
theorem groupStats_274_82_41 : statsWU 274 82 41 = (412776, 64753059, 21979608, 12101895099) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_275_82_41 : statsWU 275 82 41 = (414540, 65238159, 22075753, 12235297599) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_276_82_41 : statsWU 276 82 41 = (416304, 65725023, 22171898, 12369672063) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_277_82_41 : statsWU 277 82 41 = (418068, 66213651, 22268043, 12505022019) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_278_82_41 : statsWU 278 82 41 = (419832, 66704043, 22364188, 12641350995) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_279_82_41 : statsWU 279 82 41 = (421596, 67196199, 22460333, 12778662519) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_280_82_41 : statsWU 280 82 41 = (423360, 67690119, 22556478, 12916960119) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_289_82_41 : statsWU 289 82 41 = (439236, 72214779, 23421783, 14206594059) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_82_41
theorem groupStats_290_82_41 : statsWU 290 82 41 = (441000, 72726339, 23517928, 14354946459) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_82_41
theorem groupStats_291_82_41 : statsWU 291 82 41 = (442764, 73239663, 23614073, 14504323743) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)

def baseRank_82_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData450
def tailRank_82_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData170
theorem rank_eq_82_42 : buildWUTables 82 42 = (baseRank_82_42, tailRank_82_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_82_42
private theorem baseStats_82_42 : tailBase 82 42 = (72324, 4152603, 3423623, 258250923) := by decide +kernel
private theorem plateStats_82_42 : tailPlate 82 42 = (1764, 96145) := by decide +kernel
theorem groupStats_236_82_42 : statsWU 236 82 42 = (345744, 47626383, 18326098, 7717968783) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_251_82_42 : statsWU 251 82 42 = (372204, 54082623, 19768273, 9293785263) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_251_82_42
theorem groupStats_252_82_42 : statsWU 252 82 42 = (373968, 54527151, 19864418, 9405806319) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_255_82_42 : statsWU 255 82 42 = (379260, 55871319, 20152853, 9747228519) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_256_82_42 : statsWU 256 82 42 = (381024, 56322903, 20248998, 9862834023) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_82_42
theorem groupStats_258_82_42 : statsWU 258 82 42 = (384552, 57231363, 20441288, 10096763355) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_82_42
theorem groupStats_259_82_42 : statsWU 259 82 42 = (386316, 57688239, 20537433, 10215094239) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_82_42
theorem groupStats_260_82_42 : statsWU 260 82 42 = (388080, 58146879, 20633578, 10334340639) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_82_42
theorem groupStats_261_82_42 : statsWU 261 82 42 = (389844, 58607283, 20729723, 10454506083) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_82_42
theorem groupStats_262_82_42 : statsWU 262 82 42 = (391608, 59069451, 20825868, 10575594099) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_82_42
theorem groupStats_263_82_42 : statsWU 263 82 42 = (393372, 59533383, 20922013, 10697608215) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_82_42
theorem groupStats_264_82_42 : statsWU 264 82 42 = (395136, 59999079, 21018158, 10820551959) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_82_42
theorem groupStats_265_82_42 : statsWU 265 82 42 = (396900, 60466539, 21114303, 10944428859) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_82_42
theorem groupStats_266_82_42 : statsWU 266 82 42 = (398664, 60935763, 21210448, 11069242443) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_82_42
theorem groupStats_268_82_42 : statsWU 268 82 42 = (402192, 61879503, 21402738, 11321693775) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_269_82_42 : statsWU 269 82 42 = (403956, 62354019, 21498883, 11449338579) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_270_82_42 : statsWU 270 82 42 = (405720, 62830299, 21595028, 11577934179) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_82_42
theorem groupStats_271_82_42 : statsWU 271 82 42 = (407484, 63308343, 21691173, 11707484103) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_82_42
theorem groupStats_272_82_42 : statsWU 272 82 42 = (409248, 63788151, 21787318, 11837991879) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_82_42
theorem groupStats_273_82_42 : statsWU 273 82 42 = (411012, 64269723, 21883463, 11969461035) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_275_82_42 : statsWU 275 82 42 = (414540, 65238159, 22075753, 12235297599) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_276_82_42 : statsWU 276 82 42 = (416304, 65725023, 22171898, 12369672063) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_277_82_42 : statsWU 277 82 42 = (418068, 66213651, 22268043, 12505022019) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_82_42
theorem groupStats_278_82_42 : statsWU 278 82 42 = (419832, 66704043, 22364188, 12641350995) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_279_82_42 : statsWU 279 82 42 = (421596, 67196199, 22460333, 12778662519) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_280_82_42 : statsWU 280 82 42 = (423360, 67690119, 22556478, 12916960119) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_289_82_42 : statsWU 289 82 42 = (439236, 72214779, 23421783, 14206594059) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_82_42
theorem groupStats_290_82_42 : statsWU 290 82 42 = (441000, 72726339, 23517928, 14354946459) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_82_42


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece20

section BundlePiece21

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q21 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_83_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData452
def tailRank_83_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData150
theorem rank_eq_83_38 : buildWUTables 83 38 = (baseRank_83_38, tailRank_83_38) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_83_38
private theorem baseStats_83_38 : tailBase 83 38 = (74451, 4325633, 3550833, 272284649) := by decide +kernel
private theorem plateStats_83_38 : tailPlate 83 38 = (1794, 98657) := by decide +kernel
theorem groupStats_223_83_38 : statsWU 223 83 38 = (327405, 43027595, 17461470, 6612745295) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_223_83_38
theorem groupStats_233_83_38 : statsWU 233 83 38 = (345345, 47126885, 18448040, 7549581065) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_233_83_38
theorem groupStats_234_83_38 : statsWU 234 83 38 = (347139, 47546681, 18546697, 7647813329) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_234_83_38
theorem groupStats_238_83_38 : statsWU 238 83 38 = (354315, 49243805, 18941325, 8049192125) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_239_83_38 : statsWU 239 83 38 = (356109, 49672571, 19039982, 8151667199) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_240_83_38 : statsWU 240 83 38 = (357903, 50103131, 19138639, 8255001599) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_241_83_38 : statsWU 241 83 38 = (359697, 50535485, 19237296, 8359198913) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_244_83_38 : statsWU 244 83 38 = (365079, 51843311, 19533267, 8677004219) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_245_83_38 : statsWU 245 83 38 = (366873, 52282841, 19631924, 8784689069) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_259_83_38 : statsWU 259 83 38 = (391989, 58624631, 21013122, 10386399179) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_259_83_38
theorem groupStats_260_83_38 : statsWU 260 83 38 = (393783, 59091071, 21111779, 10507673579) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_279_83_38 : statsWU 279 83 38 = (427869, 68294291, 22986262, 12993565559) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_83_38
theorem groupStats_280_83_38 : statsWU 280 83 38 = (429663, 68796611, 23084919, 13134215159) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_83_38
theorem groupStats_281_83_38 : statsWU 281 83 38 = (431457, 69300725, 23183576, 13275871193) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_83_38
theorem groupStats_282_83_38 : statsWU 282 83 38 = (433251, 69806633, 23282233, 13418537249) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_83_38
theorem groupStats_283_83_38 : statsWU 283 83 38 = (435045, 70314335, 23380890, 13562216915) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_83_38
theorem groupStats_286_83_38 : statsWU 286 83 38 = (440427, 71848205, 23676861, 13999373453) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_287_83_38 : statsWU 287 83 38 = (442221, 72363083, 23775518, 14147143439) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_288_83_38 : statsWU 288 83 38 = (444015, 72879755, 23874175, 14295944975) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_289_83_38 : statsWU 289 83 38 = (445809, 73398221, 23972832, 14445781649) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_290_83_38 : statsWU 290 83 38 = (447603, 73918481, 24071489, 14596657049) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_291_83_38 : statsWU 291 83 38 = (449397, 74440535, 24170146, 14748574763) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_292_83_38 : statsWU 292 83 38 = (451191, 74964383, 24268803, 14901538379) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_293_83_38 : statsWU 293 83 38 = (452985, 75490025, 24367460, 15055551485) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_294_83_38 : statsWU 294 83 38 = (454779, 76017461, 24466117, 15210617669) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_295_83_38 : statsWU 295 83 38 = (456573, 76546691, 24564774, 15366740519) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)

def baseRank_83_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData453
def tailRank_83_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData157
theorem rank_eq_83_39 : buildWUTables 83 39 = (baseRank_83_39, tailRank_83_39) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_83_39
private theorem baseStats_83_39 : tailBase 83 39 = (74700, 4341000, 3570860, 273269100) := by decide +kernel
private theorem plateStats_83_39 : tailPlate 83 39 = (1800, 99140) := by decide +kernel
theorem groupStats_233_83_39 : statsWU 233 83 39 = (346500, 47285400, 18541000, 7574904300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_233_83_39
theorem groupStats_234_83_39 : statsWU 234 83 39 = (348300, 47706600, 18640140, 7673465100) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_234_83_39
theorem groupStats_240_83_39 : statsWU 240 83 39 = (359100, 50271600, 19234980, 8282684100) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_241_83_39 : statsWU 241 83 39 = (360900, 50705400, 19334120, 8387229900) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_244_83_39 : statsWU 244 83 39 = (366300, 52017600, 19631540, 8706098100) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_247_83_39 : statsWU 247 83 39 = (371700, 53346000, 19928960, 9032888100) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_248_83_39 : statsWU 248 83 39 = (373500, 53792400, 20028100, 9143595300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_248_83_39
theorem groupStats_249_83_39 : statsWU 249 83 39 = (375300, 54240600, 20127240, 9255197100) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_250_83_39 : statsWU 250 83 39 = (377100, 54690600, 20226380, 9367697100) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_250_83_39
theorem groupStats_251_83_39 : statsWU 251 83 39 = (378900, 55142400, 20325520, 9481098900) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_252_83_39 : statsWU 252 83 39 = (380700, 55596000, 20424660, 9595406100) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_253_83_39 : statsWU 253 83 39 = (382500, 56051400, 20523800, 9710622300) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_254_83_39 : statsWU 254 83 39 = (384300, 56508600, 20622940, 9826751100) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_255_83_39 : statsWU 255 83 39 = (386100, 56967600, 20722080, 9943796100) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_256_83_39 : statsWU 256 83 39 = (387900, 57428400, 20821220, 10061760900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_83_39
theorem groupStats_259_83_39 : statsWU 259 83 39 = (393300, 58821600, 21118640, 10421210100) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_279_83_39 : statsWU 279 83 39 = (429300, 68523600, 23101440, 13037096100) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_83_39
theorem groupStats_280_83_39 : statsWU 280 83 39 = (431100, 69027600, 23200580, 13178216100) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_83_39
theorem groupStats_281_83_39 : statsWU 281 83 39 = (432900, 69533400, 23299720, 13320345900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_83_39
theorem groupStats_282_83_39 : statsWU 282 83 39 = (434700, 70041000, 23398860, 13463489100) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_83_39
theorem groupStats_285_83_39 : statsWU 285 83 39 = (440100, 71574600, 23696280, 13899035100) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_286_83_39 : statsWU 286 83 39 = (441900, 72089400, 23795420, 14046267900) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_287_83_39 : statsWU 287 83 39 = (443700, 72606000, 23894560, 14194532100) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_288_83_39 : statsWU 288 83 39 = (445500, 73124400, 23993700, 14343831300) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_289_83_39 : statsWU 289 83 39 = (447300, 73644600, 24092840, 14494169100) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_290_83_39 : statsWU 290 83 39 = (449100, 74166600, 24191980, 14645549100) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_291_83_39 : statsWU 291 83 39 = (450900, 74690400, 24291120, 14797974900) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_292_83_39 : statsWU 292 83 39 = (452700, 75216000, 24390260, 14951450100) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_293_83_39 : statsWU 293 83 39 = (454500, 75743400, 24489400, 15105978300) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_294_83_39 : statsWU 294 83 39 = (456300, 76272600, 24588540, 15261563100) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)

def baseRank_83_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData454
def tailRank_83_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData163
theorem rank_eq_83_40 : buildWUTables 83 40 = (baseRank_83_40, tailRank_83_40) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_83_40
private theorem baseStats_83_40 : tailBase 83 40 = (74866, 4351248, 3584384, 273925674) := by decide +kernel
private theorem plateStats_83_40 : tailPlate 83 40 = (1804, 99466) := by decide +kernel
theorem groupStats_233_83_40 : statsWU 233 83 40 = (347270, 47391080, 18603750, 7591786730) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_233_83_40
theorem groupStats_234_83_40 : statsWU 234 83 40 = (349074, 47813216, 18703216, 7690566554) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_234_83_40
theorem groupStats_240_83_40 : statsWU 240 83 40 = (359898, 50383916, 19300012, 8301139374) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_241_83_40 : statsWU 241 83 40 = (361702, 50818680, 19399478, 8405917498) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_244_83_40 : statsWU 244 83 40 = (367114, 52133796, 19697876, 8725494294) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_246_83_40 : statsWU 246 83 40 = (370722, 53019560, 19896808, 8942950258) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_83_40
theorem groupStats_247_83_40 : statsWU 247 83 40 = (372526, 53465148, 19996274, 9053010494) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_248_83_40 : statsWU 248 83 40 = (374330, 53912540, 20095740, 9163963710) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_248_83_40
theorem groupStats_249_83_40 : statsWU 249 83 40 = (376134, 54361736, 20195206, 9275813514) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_250_83_40 : statsWU 250 83 40 = (377938, 54812736, 20294672, 9388563514) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_251_83_40 : statsWU 251 83 40 = (379742, 55265540, 20394138, 9502217318) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_252_83_40 : statsWU 252 83 40 = (381546, 55720148, 20493604, 9616778534) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_253_83_40 : statsWU 253 83 40 = (383350, 56176560, 20593070, 9732250770) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_254_83_40 : statsWU 254 83 40 = (385154, 56634776, 20692536, 9848637634) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_255_83_40 : statsWU 255 83 40 = (386958, 57094796, 20792002, 9965942734) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_83_40
theorem groupStats_278_83_40 : statsWU 278 83 40 = (428450, 68173160, 23079720, 12925691570) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_83_40
theorem groupStats_279_83_40 : statsWU 279 83 40 = (430254, 68676476, 23179186, 13066116734) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_83_40
theorem groupStats_280_83_40 : statsWU 280 83 40 = (432058, 69181596, 23278652, 13207550334) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_83_40
theorem groupStats_281_83_40 : statsWU 281 83 40 = (433862, 69688520, 23378118, 13349995978) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_83_40
theorem groupStats_282_83_40 : statsWU 282 83 40 = (435666, 70197248, 23477584, 13493457274) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_83_40
theorem groupStats_285_83_40 : statsWU 285 83 40 = (441078, 71734256, 23775982, 13929971154) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_286_83_40 : statsWU 286 83 40 = (442882, 72250200, 23875448, 14077531138) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_287_83_40 : statsWU 287 83 40 = (444686, 72767948, 23974914, 14226124814) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_288_83_40 : statsWU 288 83 40 = (446490, 73287500, 24074380, 14375755790) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_289_83_40 : statsWU 289 83 40 = (448294, 73808856, 24173846, 14526427674) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_290_83_40 : statsWU 290 83 40 = (450098, 74332016, 24273312, 14678144074) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_291_83_40 : statsWU 291 83 40 = (451902, 74856980, 24372778, 14830908598) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_292_83_40 : statsWU 292 83 40 = (453706, 75383748, 24472244, 14984724854) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_293_83_40 : statsWU 293 83 40 = (455510, 75912320, 24571710, 15139596450) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)

def baseRank_83_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData455
def tailRank_83_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData171
theorem rank_eq_83_41 : buildWUTables 83 41 = (baseRank_83_41, tailRank_83_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_83_41
private theorem baseStats_83_41 : tailBase 83 41 = (74949, 4356373, 3591231, 274254043) := by decide +kernel
private theorem plateStats_83_41 : tailPlate 83 41 = (1806, 99631) := by decide +kernel
theorem groupStats_233_83_41 : statsWU 233 83 41 = (347655, 47443921, 18635512, 7600228027) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_233_83_41
theorem groupStats_235_83_41 : statsWU 235 83 41 = (351267, 48290935, 18834774, 7798853713) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_240_83_41 : statsWU 240 83 41 = (360297, 50440075, 19332929, 8310367093) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_244_83_41 : statsWU 244 83 41 = (367521, 52191895, 19731453, 8735192473) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_246_83_41 : statsWU 246 83 41 = (371133, 53078641, 19930715, 8952889519) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_83_41
theorem groupStats_247_83_41 : statsWU 247 83 41 = (372939, 53524723, 20030346, 9063071773) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_248_83_41 : statsWU 248 83 41 = (374745, 53972611, 20129977, 9174147997) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_248_83_41
theorem groupStats_249_83_41 : statsWU 249 83 41 = (376551, 54422305, 20229608, 9286121803) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_250_83_41 : statsWU 250 83 41 = (378357, 54873805, 20329239, 9398996803) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_251_83_41 : statsWU 251 83 41 = (380163, 55327111, 20428870, 9512776609) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_252_83_41 : statsWU 252 83 41 = (381969, 55782223, 20528501, 9627464833) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_253_83_41 : statsWU 253 83 41 = (383775, 56239141, 20628132, 9743065087) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_259_83_41 : statsWU 259 83 41 = (394611, 59018575, 21225918, 10456021513) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_265_83_41 : statsWU 265 83 41 = (405447, 61863025, 21823704, 11202721243) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_83_41
theorem groupStats_266_83_41 : statsWU 266 83 41 = (407253, 62343421, 21923335, 11330506579) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_83_41
theorem groupStats_267_83_41 : statsWU 267 83 41 = (409059, 62825623, 22022966, 11459254513) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_268_83_41 : statsWU 268 83 41 = (410865, 63309631, 22122597, 11588968657) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_83_41
theorem groupStats_269_83_41 : statsWU 269 83 41 = (412671, 63795445, 22222228, 11719652623) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_271_83_41 : statsWU 271 83 41 = (416283, 64772491, 22421490, 11983944469) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_83_41
theorem groupStats_272_83_41 : statsWU 272 83 41 = (418089, 65263723, 22521121, 12117559573) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_83_41
theorem groupStats_273_83_41 : statsWU 273 83 41 = (419895, 65756761, 22620752, 12252158947) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_274_83_41 : statsWU 274 83 41 = (421701, 66251605, 22720383, 12387746203) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_275_83_41 : statsWU 275 83 41 = (423507, 66748255, 22820014, 12524324953) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_276_83_41 : statsWU 276 83 41 = (425313, 67246711, 22919645, 12661898809) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_277_83_41 : statsWU 277 83 41 = (427119, 67746973, 23019276, 12800471383) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_278_83_41 : statsWU 278 83 41 = (428925, 68249041, 23118907, 12940046287) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_83_41
theorem groupStats_279_83_41 : statsWU 279 83 41 = (430731, 68752915, 23218538, 13080627133) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_83_41
theorem groupStats_280_83_41 : statsWU 280 83 41 = (432537, 69258595, 23318169, 13222217533) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_83_41
theorem groupStats_281_83_41 : statsWU 281 83 41 = (434343, 69766081, 23417800, 13364821099) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_83_41
theorem groupStats_282_83_41 : statsWU 282 83 41 = (436149, 70275373, 23517431, 13508441443) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_83_41
theorem groupStats_285_83_41 : statsWU 285 83 41 = (441567, 71814085, 23816324, 13945439263) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_286_83_41 : statsWU 286 83 41 = (443373, 72330601, 23915955, 14093162839) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_287_83_41 : statsWU 287 83 41 = (445179, 72848923, 24015586, 14241921253) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_288_83_41 : statsWU 288 83 41 = (446985, 73369051, 24115217, 14391718117) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_289_83_41 : statsWU 289 83 41 = (448791, 73890985, 24214848, 14542557043) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_290_83_41 : statsWU 290 83 41 = (450597, 74414725, 24314479, 14694441643) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_291_83_41 : statsWU 291 83 41 = (452403, 74940271, 24414110, 14847375529) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_292_83_41 : statsWU 292 83 41 = (454209, 75467623, 24513741, 15001362313) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)

def baseRank_83_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData455
def tailRank_83_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData171
theorem rank_eq_83_42 : buildWUTables 83 42 = (baseRank_83_42, tailRank_83_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_83_42
private theorem baseStats_83_42 : tailBase 83 42 = (74949, 4356373, 3591231, 274254043) := by decide +kernel
private theorem plateStats_83_42 : tailPlate 83 42 = (1806, 99631) := by decide +kernel
theorem groupStats_247_83_42 : statsWU 247 83 42 = (372939, 53524723, 20030346, 9063071773) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_248_83_42 : statsWU 248 83 42 = (374745, 53972611, 20129977, 9174147997) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_248_83_42
theorem groupStats_249_83_42 : statsWU 249 83 42 = (376551, 54422305, 20229608, 9286121803) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_250_83_42 : statsWU 250 83 42 = (378357, 54873805, 20329239, 9398996803) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_252_83_42 : statsWU 252 83 42 = (381969, 55782223, 20528501, 9627464833) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_254_83_42 : statsWU 254 83 42 = (385581, 56697865, 20727763, 9859580983) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_258_83_42 : statsWU 258 83 42 = (392805, 58550821, 21126287, 10334873227) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_258_83_42
theorem groupStats_265_83_42 : statsWU 265 83 42 = (405447, 61863025, 21823704, 11202721243) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_83_42
theorem groupStats_266_83_42 : statsWU 266 83 42 = (407253, 62343421, 21923335, 11330506579) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_83_42
theorem groupStats_268_83_42 : statsWU 268 83 42 = (410865, 63309631, 22122597, 11588968657) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_83_42
theorem groupStats_269_83_42 : statsWU 269 83 42 = (412671, 63795445, 22222228, 11719652623) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_270_83_42 : statsWU 270 83 42 = (414477, 64283065, 22321859, 11851310023) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_83_42
theorem groupStats_271_83_42 : statsWU 271 83 42 = (416283, 64772491, 22421490, 11983944469) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_83_42
theorem groupStats_272_83_42 : statsWU 272 83 42 = (418089, 65263723, 22521121, 12117559573) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_83_42
theorem groupStats_273_83_42 : statsWU 273 83 42 = (419895, 65756761, 22620752, 12252158947) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_274_83_42 : statsWU 274 83 42 = (421701, 66251605, 22720383, 12387746203) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_275_83_42 : statsWU 275 83 42 = (423507, 66748255, 22820014, 12524324953) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_276_83_42 : statsWU 276 83 42 = (425313, 67246711, 22919645, 12661898809) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_83_42
theorem groupStats_277_83_42 : statsWU 277 83 42 = (427119, 67746973, 23019276, 12800471383) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_83_42
theorem groupStats_278_83_42 : statsWU 278 83 42 = (428925, 68249041, 23118907, 12940046287) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_83_42
theorem groupStats_279_83_42 : statsWU 279 83 42 = (430731, 68752915, 23218538, 13080627133) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_83_42
theorem groupStats_280_83_42 : statsWU 280 83 42 = (432537, 69258595, 23318169, 13222217533) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_83_42
theorem groupStats_281_83_42 : statsWU 281 83 42 = (434343, 69766081, 23417800, 13364821099) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_83_42
theorem groupStats_282_83_42 : statsWU 282 83 42 = (436149, 70275373, 23517431, 13508441443) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_83_42
theorem groupStats_285_83_42 : statsWU 285 83 42 = (441567, 71814085, 23816324, 13945439263) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_286_83_42 : statsWU 286 83 42 = (443373, 72330601, 23915955, 14093162839) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_287_83_42 : statsWU 287 83 42 = (445179, 72848923, 24015586, 14241921253) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_288_83_42 : statsWU 288 83 42 = (446985, 73369051, 24115217, 14391718117) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_289_83_42 : statsWU 289 83 42 = (448791, 73890985, 24214848, 14542557043) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_290_83_42 : statsWU 290 83 42 = (450597, 74414725, 24314479, 14694441643) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_291_83_42 : statsWU 291 83 42 = (452403, 74940271, 24414110, 14847375529) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece21

section BundlePiece22

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q22 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_84_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData456
def tailRank_84_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData151
theorem rank_eq_84_38 : buildWUTables 84 38 = (baseRank_84_38, tailRank_84_38) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_38
private theorem baseStats_84_38 : tailBase 84 38 = (76986, 4526899, 3711734, 288404831) := by decide +kernel
private theorem plateStats_84_38 : tailPlate 84 38 = (1833, 101933) := by decide +kernel
theorem groupStats_231_84_38 : statsWU 231 84 38 = (348270, 47254129, 18797818, 7513104677) :=
  statsWU_of_cached (by decide) baseStats_84_38 plateStats_84_38 (by decide +kernel)
theorem groupStats_267_84_38 : statsWU 267 84 38 = (414258, 63718135, 22467406, 11627995379) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_84_38

def baseRank_84_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData457
def tailRank_84_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData158
theorem rank_eq_84_39 : buildWUTables 84 39 = (baseRank_84_39, tailRank_84_39) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_39
private theorem baseStats_84_39 : tailBase 84 39 = (77280, 4545260, 3735520, 289595300) := by decide +kernel
private theorem plateStats_84_39 : tailPlate 84 39 = (1840, 102500) := by decide +kernel
theorem groupStats_231_84_39 : statsWU 231 84 39 = (349600, 47435660, 18905520, 7541885380) :=
  statsWU_of_cached (by decide) baseStats_84_39 plateStats_84_39 (by decide +kernel)
theorem groupStats_236_84_39 : statsWU 236 84 39 = (358800, 49588460, 19418020, 8045658980) :=
  statsWU_of_cached (by decide) baseStats_84_39 plateStats_84_39 (by decide +kernel)
theorem groupStats_237_84_39 : statsWU 237 84 39 = (360640, 50024540, 19520520, 8149009940) :=
  statsWU_of_cached (by decide) baseStats_84_39 plateStats_84_39 (by decide +kernel)
theorem groupStats_238_84_39 : statsWU 238 84 39 = (362480, 50462460, 19623020, 8253234900) :=
  statsWU_of_cached (by decide) baseStats_84_39 plateStats_84_39 (by decide +kernel)
theorem groupStats_240_84_39 : statsWU 240 84 39 = (366160, 51343820, 19828020, 8464321540) :=
  statsWU_of_cached (by decide) baseStats_84_39 plateStats_84_39 (by decide +kernel)
theorem groupStats_275_84_39 : statsWU 275 84 39 = (430560, 67959020, 23415520, 12757611940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_84_39
theorem groupStats_276_84_39 : statsWU 276 84 39 = (432400, 68466860, 23518020, 12897775780) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_84_39
theorem groupStats_277_84_39 : statsWU 277 84 39 = (434240, 68976540, 23620520, 13038957140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_84_39
theorem groupStats_278_84_39 : statsWU 278 84 39 = (436080, 69488060, 23723020, 13181159700) :=
  statsWU_of_cached (by decide) baseStats_84_39 plateStats_84_39 (by decide +kernel)
theorem groupStats_279_84_39 : statsWU 279 84 39 = (437920, 70001420, 23825520, 13324387140) :=
  statsWU_of_cached (by decide) baseStats_84_39 plateStats_84_39 (by decide +kernel)
theorem groupStats_280_84_39 : statsWU 280 84 39 = (439760, 70516620, 23928020, 13468643140) :=
  statsWU_of_cached (by decide) baseStats_84_39 plateStats_84_39 (by decide +kernel)
theorem groupStats_281_84_39 : statsWU 281 84 39 = (441600, 71033660, 24030520, 13613931380) :=
  statsWU_of_cached (by decide) baseStats_84_39 plateStats_84_39 (by decide +kernel)
theorem groupStats_286_84_39 : statsWU 286 84 39 = (450800, 73646460, 24543020, 14355984980) :=
  statsWU_of_cached (by decide) baseStats_84_39 plateStats_84_39 (by decide +kernel)
theorem groupStats_287_84_39 : statsWU 287 84 39 = (452640, 74174540, 24645520, 14507543940) :=
  statsWU_of_cached (by decide) baseStats_84_39 plateStats_84_39 (by decide +kernel)
theorem groupStats_288_84_39 : statsWU 288 84 39 = (454480, 74704460, 24748020, 14660160900) :=
  statsWU_of_cached (by decide) baseStats_84_39 plateStats_84_39 (by decide +kernel)
theorem groupStats_289_84_39 : statsWU 289 84 39 = (456320, 75236220, 24850520, 14813839540) :=
  statsWU_of_cached (by decide) baseStats_84_39 plateStats_84_39 (by decide +kernel)
theorem groupStats_290_84_39 : statsWU 290 84 39 = (458160, 75769820, 24953020, 14968583540) :=
  statsWU_of_cached (by decide) baseStats_84_39 plateStats_84_39 (by decide +kernel)
theorem groupStats_291_84_39 : statsWU 291 84 39 = (460000, 76305260, 25055520, 15124396580) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_84_39
theorem groupStats_292_84_39 : statsWU 292 84 39 = (461840, 76842540, 25158020, 15281282340) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_84_39
theorem groupStats_293_84_39 : statsWU 293 84 39 = (463680, 77381660, 25260520, 15439244500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_293_84_39
theorem groupStats_294_84_39 : statsWU 294 84 39 = (465520, 77922620, 25363020, 15598286740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_294_84_39
theorem groupStats_295_84_39 : statsWU 295 84 39 = (467360, 78465420, 25465520, 15758412740) :=
  statsWU_of_cached (by decide) baseStats_84_39 plateStats_84_39 (by decide +kernel)

def baseRank_84_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData458
def tailRank_84_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData164
theorem rank_eq_84_40 : buildWUTables 84 40 = (baseRank_84_40, tailRank_84_40) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_40
private theorem baseStats_84_40 : tailBase 84 40 = (77490, 4558380, 3752730, 290446050) := by decide +kernel
private theorem plateStats_84_40 : tailPlate 84 40 = (1845, 102910) := by decide +kernel
theorem groupStats_235_84_40 : statsWU 235 84 40 = (357930, 49288560, 19395050, 7964826870) :=
  statsWU_of_cached (by decide) baseStats_84_40 plateStats_84_40 (by decide +kernel)
theorem groupStats_236_84_40 : statsWU 236 84 40 = (359775, 49723980, 19497960, 8067585990) :=
  statsWU_of_cached (by decide) baseStats_84_40 plateStats_84_40 (by decide +kernel)
theorem groupStats_237_84_40 : statsWU 237 84 40 = (361620, 50161245, 19600870, 8171217795) :=
  statsWU_of_cached (by decide) baseStats_84_40 plateStats_84_40 (by decide +kernel)
theorem groupStats_238_84_40 : statsWU 238 84 40 = (363465, 50600355, 19703780, 8275725975) :=
  statsWU_of_cached (by decide) baseStats_84_40 plateStats_84_40 (by decide +kernel)
theorem groupStats_245_84_40 : statsWU 245 84 40 = (376380, 53725785, 20424150, 9032131695) :=
  statsWU_of_cached (by decide) baseStats_84_40 plateStats_84_40 (by decide +kernel)
theorem groupStats_246_84_40 : statsWU 246 84 40 = (378225, 54179655, 20527060, 9143783715) :=
  statsWU_of_cached (by decide) baseStats_84_40 plateStats_84_40 (by decide +kernel)
theorem groupStats_247_84_40 : statsWU 247 84 40 = (380070, 54635370, 20629970, 9256345320) :=
  statsWU_of_cached (by decide) baseStats_84_40 plateStats_84_40 (by decide +kernel)
theorem groupStats_274_84_40 : statsWU 274 84 40 = (429885, 67637085, 23408540, 12652815045) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_84_40
theorem groupStats_275_84_40 : statsWU 275 84 40 = (431730, 68144460, 23511450, 12792343170) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_84_40
theorem groupStats_276_84_40 : statsWU 276 84 40 = (433575, 68653680, 23614360, 12932887890) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_84_40
theorem groupStats_277_84_40 : statsWU 277 84 40 = (435420, 69164745, 23717270, 13074452895) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_84_40
theorem groupStats_278_84_40 : statsWU 278 84 40 = (437265, 69677655, 23820180, 13217041875) :=
  statsWU_of_cached (by decide) baseStats_84_40 plateStats_84_40 (by decide +kernel)
theorem groupStats_279_84_40 : statsWU 279 84 40 = (439110, 70192410, 23923090, 13360658520) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_279_84_40
theorem groupStats_280_84_40 : statsWU 280 84 40 = (440955, 70709010, 24026000, 13505306520) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_84_40
theorem groupStats_281_84_40 : statsWU 281 84 40 = (442800, 71227455, 24128910, 13650989565) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_84_40
theorem groupStats_285_84_40 : statsWU 285 84 40 = (450180, 73319685, 24540550, 14244145995) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_84_40
theorem groupStats_286_84_40 : statsWU 286 84 40 = (452025, 73847355, 24643460, 14395059615) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_84_40
theorem groupStats_288_84_40 : statsWU 288 84 40 = (455715, 74908230, 24849280, 14700062100) :=
  statsWU_of_cached (by decide) baseStats_84_40 plateStats_84_40 (by decide +kernel)
theorem groupStats_289_84_40 : statsWU 289 84 40 = (457560, 75441435, 24952190, 14854158345) :=
  statsWU_of_cached (by decide) baseStats_84_40 plateStats_84_40 (by decide +kernel)
theorem groupStats_290_84_40 : statsWU 290 84 40 = (459405, 75976485, 25055100, 15009322845) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_84_40
theorem groupStats_291_84_40 : statsWU 291 84 40 = (461250, 76513380, 25158010, 15165559290) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_84_40
theorem groupStats_292_84_40 : statsWU 292 84 40 = (463095, 77052120, 25260920, 15322871370) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_84_40
theorem groupStats_293_84_40 : statsWU 293 84 40 = (464940, 77592705, 25363830, 15481262775) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_293_84_40
theorem groupStats_294_84_40 : statsWU 294 84 40 = (466785, 78135135, 25466740, 15640737195) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_294_84_40

def baseRank_84_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData459
def tailRank_84_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData172
theorem rank_eq_84_41 : buildWUTables 84 41 = (baseRank_84_41, tailRank_84_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_41
private theorem baseStats_84_41 : tailBase 84 41 = (77616, 4566254, 3763186, 290956666) := by decide +kernel
private theorem plateStats_84_41 : tailPlate 84 41 = (1848, 103159) := by decide +kernel
theorem groupStats_235_84_41 : statsWU 235 84 41 = (358512, 49369166, 19443354, 7977816154) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_237_84_41 : statsWU 237 84 41 = (362208, 50243270, 19649672, 8184542674) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_238_84_41 : statsWU 238 84 41 = (364056, 50683094, 19752831, 8289220786) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_245_84_41 : statsWU 245 84 41 = (376992, 53813606, 20474944, 9046856434) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_246_84_41 : statsWU 246 84 41 = (378840, 54268214, 20578103, 9158690002) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_84_41
theorem groupStats_250_84_41 : statsWU 250 84 41 = (386232, 56105126, 20990739, 9615171874) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_255_84_41 : statsWU 255 84 41 = (395472, 58442846, 21506534, 10206633514) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_259_84_41 : statsWU 259 84 41 = (402864, 60346286, 21919170, 10696778554) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_84_41
theorem groupStats_264_84_41 : statsWU 264 84 41 = (412104, 62767166, 22434965, 11331067594) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_265_84_41 : statsWU 265 84 41 = (413952, 63256886, 22538124, 11460843394) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_268_84_41 : statsWU 268 84 41 = (419496, 64737134, 22847601, 11856073306) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_84_41
theorem groupStats_269_84_41 : statsWU 269 84 41 = (421344, 65234246, 22950760, 11989796434) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_270_84_41 : statsWU 270 84 41 = (423192, 65733206, 23053919, 12124515634) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_84_41
theorem groupStats_271_84_41 : statsWU 271 84 41 = (425040, 66234014, 23157078, 12260234602) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_84_41
theorem groupStats_272_84_41 : statsWU 272 84 41 = (426888, 66736670, 23260237, 12396957034) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_272_84_41
theorem groupStats_273_84_41 : statsWU 273 84 41 = (428736, 67241174, 23363396, 12534686626) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_84_41
theorem groupStats_274_84_41 : statsWU 274 84 41 = (430584, 67747526, 23466555, 12673427074) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_84_41
theorem groupStats_275_84_41 : statsWU 275 84 41 = (432432, 68255726, 23569714, 12813182074) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_84_41
theorem groupStats_276_84_41 : statsWU 276 84 41 = (434280, 68765774, 23672873, 12953955322) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_84_41
theorem groupStats_277_84_41 : statsWU 277 84 41 = (436128, 69277670, 23776032, 13095750514) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_84_41
theorem groupStats_278_84_41 : statsWU 278 84 41 = (437976, 69791414, 23879191, 13238571346) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_279_84_41 : statsWU 279 84 41 = (439824, 70307006, 23982350, 13382421514) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_279_84_41
theorem groupStats_280_84_41 : statsWU 280 84 41 = (441672, 70824446, 24085509, 13527304714) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_84_41
theorem groupStats_281_84_41 : statsWU 281 84 41 = (443520, 71343734, 24188668, 13673224642) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_84_41
theorem groupStats_285_84_41 : statsWU 285 84 41 = (450912, 73439366, 24601304, 14267345554) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_84_41
theorem groupStats_286_84_41 : statsWU 286 84 41 = (452760, 73967894, 24704463, 14418504562) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_84_41
theorem groupStats_288_84_41 : statsWU 288 84 41 = (456456, 75030494, 24910781, 14724002986) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_289_84_41 : statsWU 289 84 41 = (458304, 75564566, 25013940, 14878349794) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_84_41
theorem groupStats_290_84_41 : statsWU 290 84 41 = (460152, 76100486, 25117099, 15033766594) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_84_41
theorem groupStats_291_84_41 : statsWU 291 84 41 = (462000, 76638254, 25220258, 15190257082) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_84_41
theorem groupStats_292_84_41 : statsWU 292 84 41 = (463848, 77177870, 25323417, 15347824954) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_84_41
theorem groupStats_293_84_41 : statsWU 293 84 41 = (465696, 77719334, 25426576, 15506473906) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_293_84_41

def baseRank_84_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData460
def tailRank_84_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData180
theorem rank_eq_84_42 : buildWUTables 84 42 = (baseRank_84_42, tailRank_84_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_42
private theorem baseStats_84_42 : tailBase 84 42 = (77658, 4568879, 3766714, 291126899) := by decide +kernel
private theorem plateStats_84_42 : tailPlate 84 42 = (1849, 103243) := by decide +kernel
theorem groupStats_245_84_42 : statsWU 245 84 42 = (377196, 53842880, 20492080, 9051764708) :=
  statsWU_of_cached (by decide) baseStats_84_42 plateStats_84_42 (by decide +kernel)
theorem groupStats_246_84_42 : statsWU 246 84 42 = (379045, 54297734, 20595323, 9163658792) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_84_42
theorem groupStats_249_84_42 : statsWU 249 84 42 = (384592, 55673390, 20905052, 9504825178) :=
  statsWU_of_cached (by decide) baseStats_84_42 plateStats_84_42 (by decide +kernel)
theorem groupStats_250_84_42 : statsWU 250 84 42 = (386441, 56135640, 21008295, 9620387678) :=
  statsWU_of_cached (by decide) baseStats_84_42 plateStats_84_42 (by decide +kernel)
theorem groupStats_264_84_42 : statsWU 264 84 42 = (412327, 62801285, 22453697, 11337211913) :=
  statsWU_of_cached (by decide) baseStats_84_42 plateStats_84_42 (by decide +kernel)
theorem groupStats_268_84_42 : statsWU 268 84 42 = (419723, 64772319, 22866669, 11862501719) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_84_42
theorem groupStats_269_84_42 : statsWU 269 84 42 = (421572, 65269700, 22969912, 11996297208) :=
  statsWU_of_cached (by decide) baseStats_84_42 plateStats_84_42 (by decide +kernel)
theorem groupStats_270_84_42 : statsWU 270 84 42 = (423421, 65768930, 23073155, 12131089308) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_84_42
theorem groupStats_271_84_42 : statsWU 271 84 42 = (425270, 66270009, 23176398, 12266881717) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_84_42
theorem groupStats_272_84_42 : statsWU 272 84 42 = (427119, 66772937, 23279641, 12403678133) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_272_84_42
theorem groupStats_274_84_42 : statsWU 274 84 42 = (430817, 67784340, 23486127, 12680297778) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_84_42
theorem groupStats_275_84_42 : statsWU 275 84 42 = (432666, 68292815, 23589370, 12820128403) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_84_42
theorem groupStats_276_84_42 : statsWU 276 84 42 = (434515, 68803139, 23692613, 12960977827) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_84_42
theorem groupStats_277_84_42 : statsWU 277 84 42 = (436364, 69315312, 23795856, 13102849748) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_84_42
theorem groupStats_278_84_42 : statsWU 278 84 42 = (438213, 69829334, 23899099, 13245747864) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_278_84_42
theorem groupStats_279_84_42 : statsWU 279 84 42 = (440062, 70345205, 24002342, 13389675873) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_84_42
theorem groupStats_280_84_42 : statsWU 280 84 42 = (441911, 70862925, 24105585, 13534637473) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_84_42
theorem groupStats_281_84_42 : statsWU 281 84 42 = (443760, 71382494, 24208828, 13680636362) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_84_42
theorem groupStats_285_84_42 : statsWU 285 84 42 = (451156, 73479260, 24621800, 14275078768) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_84_42
theorem groupStats_286_84_42 : statsWU 286 84 42 = (453005, 74008074, 24725043, 14426319572) :=
  statsWU_of_cached (by decide) baseStats_84_42 plateStats_84_42 (by decide +kernel)
theorem groupStats_288_84_42 : statsWU 288 84 42 = (456703, 75071249, 24931529, 14731983309) :=
  statsWU_of_cached (by decide) baseStats_84_42 plateStats_84_42 (by decide +kernel)
theorem groupStats_289_84_42 : statsWU 289 84 42 = (458552, 75605610, 25034772, 14886413638) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_84_42
theorem groupStats_290_84_42 : statsWU 290 84 42 = (460401, 76141820, 25138015, 15041914538) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_84_42
theorem groupStats_291_84_42 : statsWU 291 84 42 = (462250, 76679879, 25241258, 15198489707) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_84_42
theorem groupStats_292_84_42 : statsWU 292 84 42 = (464099, 77219787, 25344501, 15356142843) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_84_42


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece22

section BundlePiece23

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q23 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_85_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData461
def tailRank_85_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData159
theorem rank_eq_85_39 : buildWUTables 85 39 = (baseRank_85_39, tailRank_85_39) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_85_39
private theorem baseStats_85_39 : tailBase 85 39 = (79900, 4755460, 3904320, 306614840) := by decide +kernel
private theorem plateStats_85_39 : tailPlate 85 39 = (1880, 105900) := by decide +kernel
theorem groupStats_272_85_39 : statsWU 272 85 39 = (433340, 67844500, 23813520, 12608977640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_85_39
theorem groupStats_285_85_39 : statsWU 285 85 39 = (457780, 74663260, 25190220, 14511753840) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_85_39
theorem groupStats_289_85_39 : statsWU 289 85 39 = (465300, 76825260, 25613820, 15133338240) :=
  statsWU_of_cached (by decide) baseStats_85_39 plateStats_85_39 (by decide +kernel)
theorem groupStats_290_85_39 : statsWU 290 85 39 = (467180, 77370460, 25719720, 15291446240) :=
  statsWU_of_cached (by decide) baseStats_85_39 plateStats_85_39 (by decide +kernel)
theorem groupStats_291_85_39 : statsWU 291 85 39 = (469060, 77917540, 25825620, 15450646520) :=
  statsWU_of_cached (by decide) baseStats_85_39 plateStats_85_39 (by decide +kernel)
theorem groupStats_292_85_39 : statsWU 292 85 39 = (470940, 78466500, 25931520, 15610942840) :=
  statsWU_of_cached (by decide) baseStats_85_39 plateStats_85_39 (by decide +kernel)
theorem groupStats_293_85_39 : statsWU 293 85 39 = (472820, 79017340, 26037420, 15772338960) :=
  statsWU_of_cached (by decide) baseStats_85_39 plateStats_85_39 (by decide +kernel)
theorem groupStats_294_85_39 : statsWU 294 85 39 = (474700, 79570060, 26143320, 15934838640) :=
  statsWU_of_cached (by decide) baseStats_85_39 plateStats_85_39 (by decide +kernel)
theorem groupStats_295_85_39 : statsWU 295 85 39 = (476580, 80124660, 26249220, 16098445640) :=
  statsWU_of_cached (by decide) baseStats_85_39 plateStats_85_39 (by decide +kernel)

def baseRank_85_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData462
def tailRank_85_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData165
theorem rank_eq_85_40 : buildWUTables 85 40 = (baseRank_85_40, tailRank_85_40) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_85_40
private theorem baseStats_85_40 : tailBase 85 40 = (80155, 4771580, 3925340, 307672610) := by decide +kernel
private theorem plateStats_85_40 : tailPlate 85 40 = (1886, 106395) := by decide +kernel
theorem groupStats_252_85_40 : statsWU 252 85 40 = (397003, 58160468, 21799700, 10048900330) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_85_40
theorem groupStats_253_85_40 : statsWU 253 85 40 = (398889, 58637626, 21906095, 10169621304) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_254_85_40 : statsWU 254 85 40 = (400775, 59116670, 22012490, 10291298480) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_255_85_40 : statsWU 255 85 40 = (402661, 59597600, 22118885, 10413935630) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_256_85_40 : statsWU 256 85 40 = (404547, 60080416, 22225280, 10537536526) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_257_85_40 : statsWU 257 85 40 = (406433, 60565118, 22331675, 10662104940) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_258_85_40 : statsWU 258 85 40 = (408319, 61051706, 22438070, 10787644644) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_259_85_40 : statsWU 259 85 40 = (410205, 61540180, 22544465, 10914159410) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_284_85_40 : statsWU 284 85 40 = (457355, 74364980, 25204340, 14404956810) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_85_40
theorem groupStats_285_85_40 : statsWU 285 85 40 = (459241, 74902490, 25310735, 14558147160) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_85_40
theorem groupStats_289_85_40 : statsWU 289 85 40 = (466785, 77071390, 25736315, 15181715340) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_290_85_40 : statsWU 290 85 40 = (468671, 77618330, 25842710, 15340327940) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_291_85_40 : statsWU 291 85 40 = (470557, 78167156, 25949105, 15500036306) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_292_85_40 : statsWU 292 85 40 = (472443, 78717868, 26055500, 15660844210) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_293_85_40 : statsWU 293 85 40 = (474329, 79270466, 26161895, 15822755424) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_294_85_40 : statsWU 294 85 40 = (476215, 79824950, 26268290, 15985773720) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_295_85_40 : statsWU 295 85 40 = (478101, 80381320, 26374685, 16149902870) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_299_85_40 : statsWU 299 85 40 = (485645, 82625660, 26800265, 16817603450) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_299_85_40

def baseRank_85_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData463
def tailRank_85_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData173
theorem rank_eq_85_41 : buildWUTables 85 41 = (baseRank_85_41, tailRank_85_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_85_41
private theorem baseStats_85_41 : tailBase 85 41 = (80325, 4782330, 3939530, 308378070) := by decide +kernel
private theorem plateStats_85_41 : tailPlate 85 41 = (1890, 106729) := by decide +kernel
theorem groupStats_251_85_41 : statsWU 251 85 41 = (395955, 57808170, 21763273, 9950243310) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_251_85_41
theorem groupStats_252_85_41 : statsWU 252 85 41 = (397845, 58284450, 21870002, 10070265870) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_85_41
theorem groupStats_253_85_41 : statsWU 253 85 41 = (399735, 58762620, 21976731, 10191242880) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_254_85_41 : statsWU 254 85 41 = (401625, 59242680, 22083460, 10313178120) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_255_85_41 : statsWU 255 85 41 = (403515, 59724630, 22190189, 10436075370) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_256_85_41 : statsWU 256 85 41 = (405405, 60208470, 22296918, 10559938410) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_257_85_41 : statsWU 257 85 41 = (407295, 60694200, 22403647, 10684771020) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_284_85_41 : statsWU 284 85 41 = (458325, 74523330, 25285330, 14435561070) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_85_41
theorem groupStats_285_85_41 : statsWU 285 85 41 = (460215, 75061980, 25392059, 14589076320) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_85_41
theorem groupStats_289_85_41 : statsWU 289 85 41 = (467775, 77235480, 25818975, 15213967020) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_290_85_41 : statsWU 290 85 41 = (469665, 77783580, 25925704, 15372916020) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_291_85_41 : statsWU 291 85 41 = (471555, 78333570, 26032433, 15532963110) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_292_85_41 : statsWU 292 85 41 = (473445, 78885450, 26139162, 15694112070) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_293_85_41 : statsWU 293 85 41 = (475335, 79439220, 26245891, 15856366680) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_294_85_41 : statsWU 294 85 41 = (477225, 79994880, 26352620, 16019730720) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)

def baseRank_85_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData464
def tailRank_85_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData181
theorem rank_eq_85_42 : buildWUTables 85 42 = (baseRank_85_42, tailRank_85_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_85_42
private theorem baseStats_85_42 : tailBase 85 42 = (80410, 4787706, 3946712, 308730884) := by decide +kernel
private theorem plateStats_85_42 : tailPlate 85 42 = (1892, 106898) := by decide +kernel
theorem groupStats_242_85_42 : statsWU 242 85 42 = (379346, 53663742, 20836596, 8921824384) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem groupStats_248_85_42 : statsWU 248 85 42 = (390698, 56450658, 21477984, 9606045372) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem groupStats_252_85_42 : statsWU 252 85 42 = (398266, 58346442, 21905576, 10080948724) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_85_42
theorem groupStats_253_85_42 : statsWU 253 85 42 = (400158, 58825118, 22012474, 10202053752) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem groupStats_254_85_42 : statsWU 254 85 42 = (402050, 59305686, 22119372, 10324118024) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem groupStats_255_85_42 : statsWU 255 85 42 = (403942, 59788146, 22226270, 10447145324) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem groupStats_256_85_42 : statsWU 256 85 42 = (405834, 60272498, 22333168, 10571139436) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem groupStats_257_85_42 : statsWU 257 85 42 = (407726, 60758742, 22440066, 10696104144) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem groupStats_271_85_42 : statsWU 271 85 42 = (434214, 67764818, 23936638, 12549641676) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_85_42
theorem groupStats_272_85_42 : statsWU 272 85 42 = (436106, 68279442, 24043536, 12689619404) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_85_42
theorem groupStats_280_85_42 : statsWU 280 85 42 = (451242, 72464546, 24898720, 13846880124) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_85_42
theorem groupStats_281_85_42 : statsWU 281 85 42 = (453134, 72996198, 25005618, 13996274336) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem groupStats_282_85_42 : statsWU 282 85 42 = (455026, 73529742, 25112516, 14146733744) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_85_42
theorem groupStats_284_85_42 : statsWU 284 85 42 = (458810, 74602506, 25326312, 14450863284) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_85_42
theorem groupStats_285_85_42 : statsWU 285 85 42 = (460702, 75141726, 25433210, 14604540984) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_85_42
theorem groupStats_289_85_42 : statsWU 289 85 42 = (468270, 77317526, 25860802, 15230092944) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem groupStats_290_85_42 : statsWU 290 85 42 = (470162, 77866206, 25967700, 15389210144) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem groupStats_291_85_42 : statsWU 291 85 42 = (472054, 78416778, 26074598, 15549426596) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem groupStats_292_85_42 : statsWU 292 85 42 = (473946, 78969242, 26181496, 15710746084) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem groupStats_293_85_42 : statsWU 293 85 42 = (475838, 79523598, 26288394, 15873172392) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)

def baseRank_86_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData465
def tailRank_86_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData166
theorem rank_eq_86_40 : buildWUTables 86 40 = (baseRank_86_40, tailRank_86_40) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_86_40
private theorem baseStats_86_40 : tailBase 86 40 = (82861, 4990930, 4102255, 325624460) := by decide +kernel
private theorem plateStats_86_40 : tailPlate 86 40 = (1927, 109921) := by decide +kernel
theorem groupStats_280_86_40 : statsWU 280 86 40 = (458626, 73755925, 25536850, 14100292575) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_86_40
theorem groupStats_281_86_40 : statsWU 281 86 40 = (460553, 74297412, 25646771, 14252450422) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_281_86_40
theorem groupStats_282_86_40 : statsWU 282 86 40 = (462480, 74840826, 25756692, 14405693170) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_283_86_40 : statsWU 283 86 40 = (464407, 75386167, 25866613, 14560024673) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_284_86_40 : statsWU 284 86 40 = (466334, 75933435, 25976534, 14715448785) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_285_86_40 : statsWU 285 86 40 = (468261, 76482630, 26086455, 14871969360) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_286_86_40 : statsWU 286 86 40 = (470188, 77033752, 26196376, 15029590252) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_292_86_40 : statsWU 292 86 40 = (481750, 80380951, 26855902, 15998638085) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_86_40
theorem groupStats_293_86_40 : statsWU 293 86 40 = (483677, 80945562, 26965823, 16164069108) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece23
