import ProximityPrize.SubmissionLower.MiddleClosingRegularCache7045Bundle000
import ProximityPrize.SubmissionLower.MiddleClosingRegularCache7045Bundle001
import ProximityPrize.SubmissionLower.AnchorStatsTail7034
import ProximityPrize.SubmissionLower.PackedRankData7040Part004
import ProximityPrize.SubmissionLower.PackedRankData7040Part000
import ProximityPrize.SubmissionLower.PackedRankData7040Part002

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q0 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_42_18 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData623
def tailRank_42_18 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData0
theorem rank_eq_42_18 : buildWUTables 42 18 = (baseRank_42_18, tailRank_42_18) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_42_18
theorem groupStats_167_42_18 : statsWU 167 42 18 = (69825, 6544075, 1888220, 741906775) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_167_42_18
theorem groupStats_168_42_18 : statsWU 168 42 18 = (70300, 6623875, 1901330, 755313175) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_168_42_18
theorem groupStats_169_42_18 : statsWU 169 42 18 = (70775, 6704150, 1914440, 768879650) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_169_42_18
theorem groupStats_170_42_18 : statsWU 170 42 18 = (71250, 6784900, 1927550, 782607150) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_170_42_18

def baseRank_42_19 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData625
def tailRank_42_19 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData2
theorem rank_eq_42_19 : buildWUTables 42 19 = (baseRank_42_19, tailRank_42_19) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_42_19
theorem groupStats_165_42_19 : statsWU 165 42 19 = (69600, 6453320, 1890990, 723110920) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_165_42_19
theorem groupStats_166_42_19 : statsWU 166 42 19 = (70080, 6533000, 1904300, 736337800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_166_42_19
theorem groupStats_167_42_19 : statsWU 167 42 19 = (70560, 6613160, 1917610, 749724520) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_167_42_19
theorem groupStats_168_42_19 : statsWU 168 42 19 = (71040, 6693800, 1930920, 763272040) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_168_42_19

def baseRank_42_20 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData626
def tailRank_42_20 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData3
theorem rank_eq_42_20 : buildWUTables 42 20 = (baseRank_42_20, tailRank_42_20) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_42_20
theorem groupStats_165_42_20 : statsWU 165 42 20 = (70035, 6493774, 1908823, 727635314) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_165_42_20
theorem groupStats_166_42_20 : statsWU 166 42 20 = (70518, 6573952, 1922256, 740944862) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_166_42_20

def baseRank_42_21 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData628
def tailRank_42_21 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData4
theorem rank_eq_42_21 : buildWUTables 42 21 = (baseRank_42_21, tailRank_42_21) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_42_21
theorem groupStats_164_42_21 : statsWU 164 42 21 = (69696, 6427399, 1901438, 715966559) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_164_42_21
theorem groupStats_165_42_21 : statsWU 165 42 21 = (70180, 6507259, 1914913, 729143459) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_165_42_21
theorem groupStats_166_42_21 : statsWU 166 42 21 = (70664, 6587603, 1928388, 742480563) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_166_42_21

def baseRank_42_22 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData628
def tailRank_42_22 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData4
theorem rank_eq_42_22 : buildWUTables 42 22 = (baseRank_42_22, tailRank_42_22) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_42_22
theorem groupStats_164_42_22 : statsWU 164 42 22 = (69696, 6427399, 1901438, 715966559) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_164_42_22
theorem groupStats_165_42_22 : statsWU 165 42 22 = (70180, 6507259, 1914913, 729143459) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_165_42_22
theorem groupStats_166_42_22 : statsWU 166 42 22 = (70664, 6587603, 1928388, 742480563) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_166_42_22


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

def baseRank_42_23 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData628
def tailRank_42_23 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData4
theorem rank_eq_42_23 : buildWUTables 42 23 = (baseRank_42_23, tailRank_42_23) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_42_23
theorem groupStats_164_42_23 : statsWU 164 42 23 = (69696, 6427399, 1901438, 715966559) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_164_42_23
theorem groupStats_165_42_23 : statsWU 165 42 23 = (70180, 6507259, 1914913, 729143459) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_165_42_23
theorem groupStats_166_42_23 : statsWU 166 42 23 = (70664, 6587603, 1928388, 742480563) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_166_42_23

def baseRank_42_24 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData628
def tailRank_42_24 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData4
theorem rank_eq_42_24 : buildWUTables 42 24 = (baseRank_42_24, tailRank_42_24) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_42_24
theorem groupStats_164_42_24 : statsWU 164 42 24 = (69696, 6427399, 1901438, 715966559) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_164_42_24
theorem groupStats_165_42_24 : statsWU 165 42 24 = (70180, 6507259, 1914913, 729143459) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_165_42_24

def baseRank_47_21 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData646
def tailRank_47_21 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData6
theorem rank_eq_47_21 : buildWUTables 47 21 = (baseRank_47_21, tailRank_47_21) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_47_21
private theorem baseStats_47_21 : tailBase 47 21 = (13959, 455103, 373043, 16118883) := by decide +kernel
private theorem plateStats_47_21 : tailPlate 47 21 = (594, 18425) := by decide +kernel
theorem groupStats_186_47_21 : statsWU 186 47 21 = (97119, 10143243, 2952543, 1280608263) :=
  statsWU_of_cached (by decide) baseStats_47_21 plateStats_47_21 (by decide +kernel)
theorem groupStats_187_47_21 : statsWU 187 47 21 = (97713, 10254321, 2970968, 1301379849) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_187_47_21
theorem groupStats_188_47_21 : statsWU 188 47 21 = (98307, 10365993, 2989393, 1322374185) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_188_47_21
theorem groupStats_189_47_21 : statsWU 189 47 21 = (98901, 10478259, 3007818, 1343592459) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_189_47_21
theorem groupStats_190_47_21 : statsWU 190 47 21 = (99495, 10591119, 3026243, 1365035859) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_190_47_21

def baseRank_47_22 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData647
def tailRank_47_22 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData9
theorem rank_eq_47_22 : buildWUTables 47 22 = (baseRank_47_22, tailRank_47_22) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_47_22
theorem groupStats_185_47_22 : statsWU 185 47 22 = (97175, 10100519, 2963688, 1268552649) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_185_47_22
theorem groupStats_186_47_22 : statsWU 186 47 22 = (97773, 10211747, 2982295, 1289241057) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_186_47_22
theorem groupStats_187_47_22 : statsWU 187 47 22 = (98371, 10323573, 3000902, 1310152519) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_187_47_22
theorem groupStats_188_47_22 : statsWU 188 47 22 = (98969, 10435997, 3019509, 1331288231) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_188_47_22
theorem groupStats_189_47_22 : statsWU 189 47 22 = (99567, 10549019, 3038116, 1352649389) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_189_47_22
theorem groupStats_190_47_22 : statsWU 190 47 22 = (100165, 10662639, 3056723, 1374237189) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_190_47_22

def baseRank_47_23 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData648
def tailRank_47_23 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData15
theorem rank_eq_47_23 : buildWUTables 47 23 = (baseRank_47_23, tailRank_47_23) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_47_23
theorem groupStats_185_47_23 : statsWU 185 47 23 = (97500, 10134400, 2978800, 1272799900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_185_47_23
theorem groupStats_186_47_23 : statsWU 186 47 23 = (98100, 10246000, 2997500, 1293557500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_186_47_23
theorem groupStats_187_47_23 : statsWU 187 47 23 = (98700, 10358200, 3016200, 1314538900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_187_47_23
theorem groupStats_188_47_23 : statsWU 188 47 23 = (99300, 10471000, 3034900, 1335745300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_188_47_23
theorem groupStats_189_47_23 : statsWU 189 47 23 = (99900, 10584400, 3053600, 1357177900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_189_47_23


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

def baseRank_47_24 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData648
def tailRank_47_24 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData15
theorem rank_eq_47_24 : buildWUTables 47 24 = (baseRank_47_24, tailRank_47_24) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_47_24
theorem groupStats_185_47_24 : statsWU 185 47 24 = (97500, 10134400, 2978800, 1272799900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_185_47_24
theorem groupStats_186_47_24 : statsWU 186 47 24 = (98100, 10246000, 2997500, 1293557500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_186_47_24
theorem groupStats_187_47_24 : statsWU 187 47 24 = (98700, 10358200, 3016200, 1314538900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_187_47_24
theorem groupStats_188_47_24 : statsWU 188 47 24 = (99300, 10471000, 3034900, 1335745300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_188_47_24
theorem groupStats_189_47_24 : statsWU 189 47 24 = (99900, 10584400, 3053600, 1357177900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_189_47_24
theorem groupStats_190_47_24 : statsWU 190 47 24 = (100500, 10698400, 3072300, 1378837900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_190_47_24

def baseRank_47_25 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData648
def tailRank_47_25 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData15
theorem rank_eq_47_25 : buildWUTables 47 25 = (baseRank_47_25, tailRank_47_25) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_47_25
theorem groupStats_185_47_25 : statsWU 185 47 25 = (97500, 10134400, 2978800, 1272799900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_185_47_25
theorem groupStats_186_47_25 : statsWU 186 47 25 = (98100, 10246000, 2997500, 1293557500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_186_47_25
theorem groupStats_187_47_25 : statsWU 187 47 25 = (98700, 10358200, 3016200, 1314538900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_187_47_25
theorem groupStats_188_47_25 : statsWU 188 47 25 = (99300, 10471000, 3034900, 1335745300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_188_47_25
theorem groupStats_189_47_25 : statsWU 189 47 25 = (99900, 10584400, 3053600, 1357177900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_189_47_25
theorem groupStats_190_47_25 : statsWU 190 47 25 = (100500, 10698400, 3072300, 1378837900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_190_47_25

def baseRank_47_26 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData648
def tailRank_47_26 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData15
theorem rank_eq_47_26 : buildWUTables 47 26 = (baseRank_47_26, tailRank_47_26) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_47_26
theorem groupStats_185_47_26 : statsWU 185 47 26 = (97500, 10134400, 2978800, 1272799900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_185_47_26
theorem groupStats_186_47_26 : statsWU 186 47 26 = (98100, 10246000, 2997500, 1293557500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_186_47_26
theorem groupStats_187_47_26 : statsWU 187 47 26 = (98700, 10358200, 3016200, 1314538900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_187_47_26
theorem groupStats_188_47_26 : statsWU 188 47 26 = (99300, 10471000, 3034900, 1335745300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_188_47_26
theorem groupStats_189_47_26 : statsWU 189 47 26 = (99900, 10584400, 3053600, 1357177900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_189_47_26
theorem groupStats_190_47_26 : statsWU 190 47 26 = (100500, 10698400, 3072300, 1378837900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_190_47_26

def baseRank_47_27 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData648
def tailRank_47_27 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData15
theorem rank_eq_47_27 : buildWUTables 47 27 = (baseRank_47_27, tailRank_47_27) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_47_27
theorem groupStats_185_47_27 : statsWU 185 47 27 = (97500, 10134400, 2978800, 1272799900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_185_47_27
theorem groupStats_186_47_27 : statsWU 186 47 27 = (98100, 10246000, 2997500, 1293557500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_186_47_27
theorem groupStats_187_47_27 : statsWU 187 47 27 = (98700, 10358200, 3016200, 1314538900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_187_47_27
theorem groupStats_188_47_27 : statsWU 188 47 27 = (99300, 10471000, 3034900, 1335745300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_188_47_27
theorem groupStats_189_47_27 : statsWU 189 47 27 = (99900, 10584400, 3053600, 1357177900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_189_47_27
theorem groupStats_190_47_27 : statsWU 190 47 27 = (100500, 10698400, 3072300, 1378837900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_190_47_27

def baseRank_48_21 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData649
def tailRank_48_21 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData7
theorem rank_eq_48_21 : buildWUTables 48 21 = (baseRank_48_21, tailRank_48_21) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_48_21
private theorem baseStats_48_21 : tailBase 48 21 = (14784, 492338, 402556, 17812718) := by decide +kernel
private theorem plateStats_48_21 : tailPlate 48 21 = (616, 19481) := by decide +kernel
theorem groupStats_181_48_21 : statsWU 181 48 21 = (97328, 9943626, 3013010, 1223491654) :=
  statsWU_of_cached (by decide) baseStats_48_21 plateStats_48_21 (by decide +kernel)
theorem groupStats_182_48_21 : statsWU 182 48 21 = (97944, 10055738, 3032491, 1243896038) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_182_48_21
theorem groupStats_183_48_21 : statsWU 183 48 21 = (98560, 10168466, 3051972, 1264525262) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_183_48_21
theorem groupStats_184_48_21 : statsWU 184 48 21 = (99176, 10281810, 3071453, 1285380558) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_184_48_21
theorem groupStats_185_48_21 : statsWU 185 48 21 = (99792, 10395770, 3090934, 1306463158) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_185_48_21
theorem groupStats_186_48_21 : statsWU 186 48 21 = (100408, 10510346, 3110415, 1327774294) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_186_48_21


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

def baseRank_48_22 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData650
def tailRank_48_22 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData10
theorem rank_eq_48_22 : buildWUTables 48 22 = (baseRank_48_22, tailRank_48_22) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_48_22
private theorem baseStats_48_22 : tailBase 48 22 = (14904, 496593, 408066, 17969463) := by decide +kernel
private theorem plateStats_48_22 : tailPlate 48 22 = (621, 19711) := by decide +kernel
theorem groupStats_182_48_22 : statsWU 182 48 22 = (98739, 10137618, 3069051, 1254004758) :=
  statsWU_of_cached (by decide) baseStats_48_22 plateStats_48_22 (by decide +kernel)
theorem groupStats_183_48_22 : statsWU 183 48 22 = (99360, 10251261, 3088762, 1274801427) :=
  statsWU_of_cached (by decide) baseStats_48_22 plateStats_48_22 (by decide +kernel)
theorem groupStats_184_48_22 : statsWU 184 48 22 = (99981, 10365525, 3108473, 1295826003) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_184_48_22
theorem groupStats_185_48_22 : statsWU 185 48 22 = (100602, 10480410, 3128184, 1317079728) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_185_48_22

def baseRank_48_23 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData651
def tailRank_48_23 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData16
theorem rank_eq_48_23 : buildWUTables 48 23 = (baseRank_48_23, tailRank_48_23) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_48_23
theorem groupStats_183_48_23 : statsWU 183 48 23 = (99840, 10300940, 3111320, 1280967220) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_183_48_23
theorem groupStats_184_48_23 : statsWU 184 48 23 = (100464, 10415756, 3131172, 1302093364) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_184_48_23
theorem groupStats_185_48_23 : statsWU 185 48 23 = (101088, 10531196, 3151024, 1323449764) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_185_48_23

def baseRank_48_24 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData653
def tailRank_48_24 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData20
theorem rank_eq_48_24 : buildWUTables 48 24 = (baseRank_48_24, tailRank_48_24) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_48_24
theorem groupStats_183_48_24 : statsWU 183 48 24 = (100000, 10317500, 3119000, 1283022500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_183_48_24
theorem groupStats_184_48_24 : statsWU 184 48 24 = (100625, 10432500, 3138900, 1304182500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_184_48_24
theorem groupStats_185_48_24 : statsWU 185 48 24 = (101250, 10548125, 3158800, 1325573125) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_185_48_24

def baseRank_48_25 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData653
def tailRank_48_25 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData20
theorem rank_eq_48_25 : buildWUTables 48 25 = (baseRank_48_25, tailRank_48_25) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_48_25
theorem groupStats_183_48_25 : statsWU 183 48 25 = (100000, 10317500, 3119000, 1283022500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_183_48_25
theorem groupStats_184_48_25 : statsWU 184 48 25 = (100625, 10432500, 3138900, 1304182500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_184_48_25
theorem groupStats_185_48_25 : statsWU 185 48 25 = (101250, 10548125, 3158800, 1325573125) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_185_48_25

def baseRank_48_26 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData653
def tailRank_48_26 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData20
theorem rank_eq_48_26 : buildWUTables 48 26 = (baseRank_48_26, tailRank_48_26) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_48_26
theorem groupStats_183_48_26 : statsWU 183 48 26 = (100000, 10317500, 3119000, 1283022500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_183_48_26
theorem groupStats_184_48_26 : statsWU 184 48 26 = (100625, 10432500, 3138900, 1304182500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_184_48_26
theorem groupStats_185_48_26 : statsWU 185 48 26 = (101250, 10548125, 3158800, 1325573125) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_185_48_26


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

def baseRank_48_27 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData653
def tailRank_48_27 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData20
theorem rank_eq_48_27 : buildWUTables 48 27 = (baseRank_48_27, tailRank_48_27) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_48_27
theorem groupStats_183_48_27 : statsWU 183 48 27 = (100000, 10317500, 3119000, 1283022500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_183_48_27
theorem groupStats_184_48_27 : statsWU 184 48 27 = (100625, 10432500, 3138900, 1304182500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_184_48_27
theorem groupStats_185_48_27 : statsWU 185 48 27 = (101250, 10548125, 3158800, 1325573125) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_185_48_27

def baseRank_49_21 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData654
def tailRank_49_21 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData8
theorem rank_eq_49_21 : buildWUTables 49 21 = (baseRank_49_21, tailRank_49_21) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_49_21
theorem groupStats_181_49_21 : statsWU 181 49 21 = (100485, 10289664, 3167703, 1266901482) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_181_49_21

def baseRank_49_22 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData655
def tailRank_49_22 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData11
theorem rank_eq_49_22 : buildWUTables 49 22 = (baseRank_49_22, tailRank_49_22) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_49_22
private theorem baseStats_49_22 : tailBase 49 22 = (15778, 536774, 440174, 19832624) := by decide +kernel
private theorem plateStats_49_22 : tailPlate 49 22 = (644, 20838) := by decide +kernel
theorem groupStats_181_49_22 : statsWU 181 49 22 = (101430, 10386754, 3211628, 1278831372) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_181_49_22
theorem groupStats_188_49_22 : statsWU 188 49 22 = (105938, 11220734, 3357494, 1433135704) :=
  statsWU_of_cached (by decide) baseStats_49_22 plateStats_49_22 (by decide +kernel)
theorem groupStats_189_49_22 : statsWU 189 49 22 = (106582, 11342450, 3378332, 1456140028) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_189_49_22
theorem groupStats_190_49_22 : statsWU 190 49 22 = (107226, 11464810, 3399170, 1479388428) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_190_49_22
theorem groupStats_191_49_22 : statsWU 191 49 22 = (107870, 11587814, 3420008, 1502882192) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_191_49_22

def baseRank_49_23 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData656
def tailRank_49_23 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData17
theorem rank_eq_49_23 : buildWUTables 49 23 = (baseRank_49_23, tailRank_49_23) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_49_23
private theorem baseStats_49_23 : tailBase 49 23 = (15876, 540324, 444824, 19966176) := by decide +kernel
private theorem plateStats_49_23 : tailPlate 49 23 = (648, 21028) := by decide +kernel
theorem groupStats_187_49_23 : statsWU 187 49 23 = (105948, 11168820, 3367716, 1419144624) :=
  statsWU_of_cached (by decide) baseStats_49_23 plateStats_49_23 (by decide +kernel)
theorem groupStats_188_49_23 : statsWU 188 49 23 = (106596, 11290644, 3388744, 1442047536) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_188_49_23
theorem groupStats_189_49_23 : statsWU 189 49 23 = (107244, 11413116, 3409772, 1465194744) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_189_49_23
theorem groupStats_190_49_23 : statsWU 190 49 23 = (107892, 11536236, 3430800, 1488587544) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_190_49_23

def baseRank_49_24 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData657
def tailRank_49_24 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData21
theorem rank_eq_49_24 : buildWUTables 49 24 = (baseRank_49_24, tailRank_49_24) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_49_24
theorem groupStats_187_49_24 : statsWU 187 49 24 = (106275, 11203400, 3383575, 1423529900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_187_49_24
theorem groupStats_188_49_24 : statsWU 188 49 24 = (106925, 11325600, 3404700, 1446503500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_188_49_24
theorem groupStats_189_49_24 : statsWU 189 49 24 = (107575, 11448450, 3425825, 1469722150) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_189_49_24
theorem groupStats_190_49_24 : statsWU 190 49 24 = (108225, 11571950, 3446950, 1493187150) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_190_49_24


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

def baseRank_49_25 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData657
def tailRank_49_25 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData21
theorem rank_eq_49_25 : buildWUTables 49 25 = (baseRank_49_25, tailRank_49_25) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_49_25
theorem groupStats_187_49_25 : statsWU 187 49 25 = (106275, 11203400, 3383575, 1423529900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_187_49_25
theorem groupStats_188_49_25 : statsWU 188 49 25 = (106925, 11325600, 3404700, 1446503500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_188_49_25
theorem groupStats_189_49_25 : statsWU 189 49 25 = (107575, 11448450, 3425825, 1469722150) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_189_49_25
theorem groupStats_190_49_25 : statsWU 190 49 25 = (108225, 11571950, 3446950, 1493187150) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_190_49_25

def baseRank_49_26 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData657
def tailRank_49_26 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData21
theorem rank_eq_49_26 : buildWUTables 49 26 = (baseRank_49_26, tailRank_49_26) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_49_26
theorem groupStats_187_49_26 : statsWU 187 49 26 = (106275, 11203400, 3383575, 1423529900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_187_49_26
theorem groupStats_188_49_26 : statsWU 188 49 26 = (106925, 11325600, 3404700, 1446503500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_188_49_26
theorem groupStats_189_49_26 : statsWU 189 49 26 = (107575, 11448450, 3425825, 1469722150) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_189_49_26
theorem groupStats_190_49_26 : statsWU 190 49 26 = (108225, 11571950, 3446950, 1493187150) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_190_49_26

def baseRank_49_27 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData657
def tailRank_49_27 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData21
theorem rank_eq_49_27 : buildWUTables 49 27 = (baseRank_49_27, tailRank_49_27) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_49_27
theorem groupStats_187_49_27 : statsWU 187 49 27 = (106275, 11203400, 3383575, 1423529900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_187_49_27
theorem groupStats_188_49_27 : statsWU 188 49 27 = (106925, 11325600, 3404700, 1446503500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_188_49_27
theorem groupStats_189_49_27 : statsWU 189 49 27 = (107575, 11448450, 3425825, 1469722150) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_189_49_27
theorem groupStats_190_49_27 : statsWU 190 49 27 = (108225, 11571950, 3446950, 1493187150) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_190_49_27

def baseRank_49_28 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData657
def tailRank_49_28 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData21
theorem rank_eq_49_28 : buildWUTables 49 28 = (baseRank_49_28, tailRank_49_28) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_49_28
theorem groupStats_187_49_28 : statsWU 187 49 28 = (106275, 11203400, 3383575, 1423529900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_187_49_28
theorem groupStats_188_49_28 : statsWU 188 49 28 = (106925, 11325600, 3404700, 1446503500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_188_49_28
theorem groupStats_189_49_28 : statsWU 189 49 28 = (107575, 11448450, 3425825, 1469722150) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_189_49_28
theorem groupStats_190_49_28 : statsWU 190 49 28 = (108225, 11571950, 3446950, 1493187150) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_190_49_28

def baseRank_50_22 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData659
def tailRank_50_22 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData12
theorem rank_eq_50_22 : buildWUTables 50 22 = (baseRank_50_22, tailRank_50_22) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_50_22
theorem groupStats_160_50_22 : statsWU 160 50 22 = (90712, 8352841, 2914330, 914101489) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_160_50_22
theorem groupStats_163_50_22 : statsWU 163 50 22 = (92713, 8677003, 2980294, 966617067) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_163_50_22
theorem groupStats_187_50_22 : statsWU 187 50 22 = (108721, 11486407, 3508006, 1460434519) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_187_50_22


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

def baseRank_51_22 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData664
def tailRank_51_22 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData13
theorem rank_eq_51_22 : buildWUTables 51 22 = (baseRank_51_22, tailRank_51_22) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_51_22
theorem groupStats_165_51_22 : statsWU 165 51 22 = (96945, 9192985, 3172068, 1036956725) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_165_51_22

def baseRank_51_23 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData665
def tailRank_51_23 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData18
theorem rank_eq_51_23 : buildWUTables 51 23 = (baseRank_51_23, tailRank_51_23) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_51_23
theorem groupStats_161_51_23 : statsWU 161 51 23 = (95004, 8818088, 3119128, 971565076) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_161_51_23

def baseRank_51_24 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData666
def tailRank_51_24 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData22
theorem rank_eq_51_24 : buildWUTables 51 24 = (baseRank_51_24, tailRank_51_24) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_51_24
theorem groupStats_181_51_24 : statsWU 181 51 24 = (109550, 11270000, 3619150, 1389397450) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_181_51_24
theorem groupStats_183_51_24 : statsWU 183 51 24 = (110950, 11525500, 3666450, 1436026550) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_183_51_24

def baseRank_52_22 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData670
def tailRank_52_22 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData14
theorem rank_eq_52_22 : buildWUTables 52 22 = (baseRank_52_22, tailRank_52_22) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_52_22
theorem groupStats_160_52_22 : statsWU 160 52 22 = (96255, 8907509, 3199783, 976434249) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_160_52_22

def baseRank_52_24 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData671
def tailRank_52_24 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData23
theorem rank_eq_52_24 : buildWUTables 52 24 = (baseRank_52_24, tailRank_52_24) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_52_24
theorem groupStats_187_52_24 : statsWU 187 52 24 = (117450, 12464200, 3953450, 1586745150) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_187_52_24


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

def baseRank_52_25 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData672
def tailRank_52_25 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData28
theorem rank_eq_52_25 : buildWUTables 52 25 = (baseRank_52_25, tailRank_52_25) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_52_25
theorem groupStats_180_52_25 : statsWU 180 52 25 = (112840, 11578294, 3802513, 1420769714) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_180_52_25

def baseRank_52_26 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData673
def tailRank_52_26 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData36
theorem rank_eq_52_26 : buildWUTables 52 26 = (baseRank_52_26, tailRank_52_26) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_52_26
theorem groupStats_179_52_26 : statsWU 179 52 26 = (112266, 11463039, 3785418, 1399104819) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_179_52_26
theorem groupStats_180_52_26 : statsWU 180 52 26 = (112995, 11594259, 3810573, 1422724419) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_180_52_26

def baseRank_52_27 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData673
def tailRank_52_27 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData36
theorem rank_eq_52_27 : buildWUTables 52 27 = (baseRank_52_27, tailRank_52_27) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_52_27
theorem groupStats_179_52_27 : statsWU 179 52 27 = (112266, 11463039, 3785418, 1399104819) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_179_52_27
theorem groupStats_180_52_27 : statsWU 180 52 27 = (112995, 11594259, 3810573, 1422724419) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_180_52_27

def baseRank_52_28 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData673
def tailRank_52_28 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData36
theorem rank_eq_52_28 : buildWUTables 52 28 = (baseRank_52_28, tailRank_52_28) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_52_28
theorem groupStats_179_52_28 : statsWU 179 52 28 = (112266, 11463039, 3785418, 1399104819) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_179_52_28
theorem groupStats_180_52_28 : statsWU 180 52 28 = (112995, 11594259, 3810573, 1422724419) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_180_52_28

def baseRank_52_29 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData673
def tailRank_52_29 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData36
theorem rank_eq_52_29 : buildWUTables 52 29 = (baseRank_52_29, tailRank_52_29) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_52_29
theorem groupStats_179_52_29 : statsWU 179 52 29 = (112266, 11463039, 3785418, 1399104819) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_179_52_29
theorem groupStats_180_52_29 : statsWU 180 52 29 = (112995, 11594259, 3810573, 1422724419) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_180_52_29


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

def baseRank_52_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData673
def tailRank_52_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData36
theorem rank_eq_52_30 : buildWUTables 52 30 = (baseRank_52_30, tailRank_52_30) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_52_30
theorem groupStats_179_52_30 : statsWU 179 52 30 = (112266, 11463039, 3785418, 1399104819) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_179_52_30
theorem groupStats_180_52_30 : statsWU 180 52 30 = (112995, 11594259, 3810573, 1422724419) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_180_52_30

def baseRank_53_23 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData674
def tailRank_53_23 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData19
theorem rank_eq_53_23 : buildWUTables 53 23 = (baseRank_53_23, tailRank_53_23) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_53_23
theorem groupStats_162_53_23 : statsWU 162 53 23 = (101556, 9524068, 3450008, 1057330144) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_162_53_23

def baseRank_53_24 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData675
def tailRank_53_24 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData24
theorem rank_eq_53_24 : buildWUTables 53 24 = (baseRank_53_24, tailRank_53_24) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_53_24
private theorem baseStats_53_24 : tailBase 53 24 = (19875, 732500, 601100, 29305250) := by decide +kernel
private theorem plateStats_53_24 : tailPlate 53 24 = (750, 26275) := by decide +kernel
theorem groupStats_197_53_24 : statsWU 197 53 24 = (128625, 14326250, 4410975, 1919054000) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_197_53_24
theorem groupStats_198_53_24 : statsWU 198 53 24 = (129375, 14474750, 4437250, 1948457000) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_198_53_24
theorem groupStats_199_53_24 : statsWU 199 53 24 = (130125, 14624000, 4463525, 1978157750) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_199_53_24
theorem groupStats_200_53_24 : statsWU 200 53 24 = (130875, 14774000, 4489800, 2008157750) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_200_53_24
theorem groupStats_201_53_24 : statsWU 201 53 24 = (131625, 14924750, 4516075, 2038458500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_201_53_24
theorem groupStats_202_53_24 : statsWU 202 53 24 = (132375, 15076250, 4542350, 2069061500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_202_53_24
theorem groupStats_203_53_24 : statsWU 203 53 24 = (133125, 15228500, 4568625, 2099968250) :=
  statsWU_of_cached (by decide) baseStats_53_24 plateStats_53_24 (by decide +kernel)

def baseRank_53_25 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData676
def tailRank_53_25 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData29
theorem rank_eq_53_25 : buildWUTables 53 25 = (baseRank_53_25, tailRank_53_25) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_53_25
private theorem baseStats_53_25 : tailBase 53 25 = (19981, 736658, 606554, 29474614) := by decide +kernel
private theorem plateStats_53_25 : tailPlate 53 25 = (754, 26481) := by decide +kernel
theorem groupStats_150_53_25 : statsWU 150 53 25 = (93873, 8236696, 3201692, 849860544) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_150_53_25
theorem groupStats_196_53_25 : statsWU 196 53 25 = (128557, 14254370, 4419818, 1900040038) :=
  statsWU_of_cached (by decide) baseStats_53_25 plateStats_53_25 (by decide +kernel)
theorem groupStats_197_53_25 : statsWU 197 53 25 = (129311, 14402908, 4446299, 1929302024) :=
  statsWU_of_cached (by decide) baseStats_53_25 plateStats_53_25 (by decide +kernel)
theorem groupStats_198_53_25 : statsWU 198 53 25 = (130065, 14552200, 4472780, 1958861840) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_198_53_25
theorem groupStats_199_53_25 : statsWU 199 53 25 = (130819, 14702246, 4499261, 1988720994) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_199_53_25
theorem groupStats_200_53_25 : statsWU 200 53 25 = (131573, 14853046, 4525742, 2018880994) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_200_53_25
theorem groupStats_201_53_25 : statsWU 201 53 25 = (132327, 15004600, 4552223, 2049343348) :=
  statsWU_of_cached (by decide) baseStats_53_25 plateStats_53_25 (by decide +kernel)

def baseRank_53_26 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData677
def tailRank_53_26 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData37
theorem rank_eq_53_26 : buildWUTables 53 26 = (baseRank_53_26, tailRank_53_26) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_53_26
private theorem baseStats_53_26 : tailBase 53 26 = (20034, 738738, 609336, 29559348) := by decide +kernel
private theorem plateStats_53_26 : tailPlate 53 26 = (756, 26586) := by decide +kernel
theorem groupStats_196_53_26 : statsWU 196 53 26 = (128898, 14292306, 4437720, 1905086484) :=
  statsWU_of_cached (by decide) baseStats_53_26 plateStats_53_26 (by decide +kernel)
theorem groupStats_197_53_26 : statsWU 197 53 26 = (129654, 14441238, 4464306, 1934426088) :=
  statsWU_of_cached (by decide) baseStats_53_26 plateStats_53_26 (by decide +kernel)
theorem groupStats_198_53_26 : statsWU 198 53 26 = (130410, 14590926, 4490892, 1964064312) :=
  statsWU_of_cached (by decide) baseStats_53_26 plateStats_53_26 (by decide +kernel)
theorem groupStats_199_53_26 : statsWU 199 53 26 = (131166, 14741370, 4517478, 1994002668) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_199_53_26
theorem groupStats_200_53_26 : statsWU 200 53 26 = (131922, 14892570, 4544064, 2024242668) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_200_53_26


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

def baseRank_53_27 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData677
def tailRank_53_27 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData37
theorem rank_eq_53_27 : buildWUTables 53 27 = (baseRank_53_27, tailRank_53_27) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_53_27
private theorem baseStats_53_27 : tailBase 53 27 = (20034, 738738, 609336, 29559348) := by decide +kernel
private theorem plateStats_53_27 : tailPlate 53 27 = (756, 26586) := by decide +kernel
theorem groupStats_196_53_27 : statsWU 196 53 27 = (128898, 14292306, 4437720, 1905086484) :=
  statsWU_of_cached (by decide) baseStats_53_27 plateStats_53_27 (by decide +kernel)
theorem groupStats_197_53_27 : statsWU 197 53 27 = (129654, 14441238, 4464306, 1934426088) :=
  statsWU_of_cached (by decide) baseStats_53_27 plateStats_53_27 (by decide +kernel)
theorem groupStats_198_53_27 : statsWU 198 53 27 = (130410, 14590926, 4490892, 1964064312) :=
  statsWU_of_cached (by decide) baseStats_53_27 plateStats_53_27 (by decide +kernel)
theorem groupStats_199_53_27 : statsWU 199 53 27 = (131166, 14741370, 4517478, 1994002668) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_199_53_27
theorem groupStats_200_53_27 : statsWU 200 53 27 = (131922, 14892570, 4544064, 2024242668) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_200_53_27

def baseRank_53_28 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData677
def tailRank_53_28 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData37
theorem rank_eq_53_28 : buildWUTables 53 28 = (baseRank_53_28, tailRank_53_28) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_53_28
private theorem baseStats_53_28 : tailBase 53 28 = (20034, 738738, 609336, 29559348) := by decide +kernel
private theorem plateStats_53_28 : tailPlate 53 28 = (756, 26586) := by decide +kernel
theorem groupStats_196_53_28 : statsWU 196 53 28 = (128898, 14292306, 4437720, 1905086484) :=
  statsWU_of_cached (by decide) baseStats_53_28 plateStats_53_28 (by decide +kernel)
theorem groupStats_197_53_28 : statsWU 197 53 28 = (129654, 14441238, 4464306, 1934426088) :=
  statsWU_of_cached (by decide) baseStats_53_28 plateStats_53_28 (by decide +kernel)
theorem groupStats_198_53_28 : statsWU 198 53 28 = (130410, 14590926, 4490892, 1964064312) :=
  statsWU_of_cached (by decide) baseStats_53_28 plateStats_53_28 (by decide +kernel)
theorem groupStats_199_53_28 : statsWU 199 53 28 = (131166, 14741370, 4517478, 1994002668) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_199_53_28
theorem groupStats_200_53_28 : statsWU 200 53 28 = (131922, 14892570, 4544064, 2024242668) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_200_53_28

def baseRank_53_29 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData677
def tailRank_53_29 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData37
theorem rank_eq_53_29 : buildWUTables 53 29 = (baseRank_53_29, tailRank_53_29) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_53_29
private theorem baseStats_53_29 : tailBase 53 29 = (20034, 738738, 609336, 29559348) := by decide +kernel
private theorem plateStats_53_29 : tailPlate 53 29 = (756, 26586) := by decide +kernel
theorem groupStats_196_53_29 : statsWU 196 53 29 = (128898, 14292306, 4437720, 1905086484) :=
  statsWU_of_cached (by decide) baseStats_53_29 plateStats_53_29 (by decide +kernel)
theorem groupStats_197_53_29 : statsWU 197 53 29 = (129654, 14441238, 4464306, 1934426088) :=
  statsWU_of_cached (by decide) baseStats_53_29 plateStats_53_29 (by decide +kernel)
theorem groupStats_198_53_29 : statsWU 198 53 29 = (130410, 14590926, 4490892, 1964064312) :=
  statsWU_of_cached (by decide) baseStats_53_29 plateStats_53_29 (by decide +kernel)
theorem groupStats_199_53_29 : statsWU 199 53 29 = (131166, 14741370, 4517478, 1994002668) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_199_53_29
theorem groupStats_200_53_29 : statsWU 200 53 29 = (131922, 14892570, 4544064, 2024242668) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_200_53_29

def baseRank_53_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData677
def tailRank_53_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData37
theorem rank_eq_53_30 : buildWUTables 53 30 = (baseRank_53_30, tailRank_53_30) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_53_30
private theorem baseStats_53_30 : tailBase 53 30 = (20034, 738738, 609336, 29559348) := by decide +kernel
private theorem plateStats_53_30 : tailPlate 53 30 = (756, 26586) := by decide +kernel
theorem groupStats_196_53_30 : statsWU 196 53 30 = (128898, 14292306, 4437720, 1905086484) :=
  statsWU_of_cached (by decide) baseStats_53_30 plateStats_53_30 (by decide +kernel)
theorem groupStats_197_53_30 : statsWU 197 53 30 = (129654, 14441238, 4464306, 1934426088) :=
  statsWU_of_cached (by decide) baseStats_53_30 plateStats_53_30 (by decide +kernel)
theorem groupStats_198_53_30 : statsWU 198 53 30 = (130410, 14590926, 4490892, 1964064312) :=
  statsWU_of_cached (by decide) baseStats_53_30 plateStats_53_30 (by decide +kernel)
theorem groupStats_199_53_30 : statsWU 199 53 30 = (131166, 14741370, 4517478, 1994002668) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_199_53_30
theorem groupStats_200_53_30 : statsWU 200 53 30 = (131922, 14892570, 4544064, 2024242668) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_200_53_30

def baseRank_55_24 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData680
def tailRank_55_24 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData25
theorem rank_eq_55_24 : buildWUTables 55 24 = (baseRank_55_24, tailRank_55_24) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_55_24
theorem groupStats_184_55_24 : statsWU 184 55 24 = (126000, 13269600, 4457700, 1666556400) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_184_55_24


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

def baseRank_55_25 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData681
def tailRank_55_25 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData31
theorem rank_eq_55_25 : buildWUTables 55 25 = (baseRank_55_25, tailRank_55_25) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_55_25
theorem groupStats_184_55_25 : statsWU 184 55 25 = (126945, 13369525, 4507295, 1679077335) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_184_55_25
theorem groupStats_191_55_25 : statsWU 191 55 25 = (132587, 14430221, 4712500, 1878510751) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_191_55_25

def baseRank_55_26 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData682
def tailRank_55_26 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData38
theorem rank_eq_55_26 : buildWUTables 55 26 = (baseRank_55_26, tailRank_55_26) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_55_26
private theorem baseStats_55_26 : tailBase 55 26 = (22275, 852795, 702225, 35425755) := by decide +kernel
private theorem plateStats_55_26 : tailPlate 55 26 = (810, 29529) := by decide +kernel
theorem groupStats_179_55_26 : statsWU 179 55 26 = (123525, 12699045, 4393350, 1553264505) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_179_55_26
theorem groupStats_183_55_26 : statsWU 183 55 26 = (126765, 13287105, 4511466, 1660001445) :=
  statsWU_of_cached (by decide) baseStats_55_26 plateStats_55_26 (by decide +kernel)
theorem groupStats_184_55_26 : statsWU 184 55 26 = (127575, 13436145, 4540995, 1687424805) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_184_55_26

def baseRank_55_27 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData683
def tailRank_55_27 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData44
theorem rank_eq_55_27 : buildWUTables 55 27 = (baseRank_55_27, tailRank_55_27) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_55_27
theorem groupStats_184_55_27 : statsWU 184 55 27 = (127890, 13469456, 4558162, 1691598594) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_184_55_27

def baseRank_55_28 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData683
def tailRank_55_28 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData44
theorem rank_eq_55_28 : buildWUTables 55 28 = (baseRank_55_28, tailRank_55_28) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_55_28
theorem groupStats_184_55_28 : statsWU 184 55 28 = (127890, 13469456, 4558162, 1691598594) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_184_55_28

def baseRank_55_29 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData683
def tailRank_55_29 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData44
theorem rank_eq_55_29 : buildWUTables 55 29 = (baseRank_55_29, tailRank_55_29) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_55_29
theorem groupStats_184_55_29 : statsWU 184 55 29 = (127890, 13469456, 4558162, 1691598594) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_184_55_29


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

def baseRank_55_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData683
def tailRank_55_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData44
theorem rank_eq_55_30 : buildWUTables 55 30 = (baseRank_55_30, tailRank_55_30) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_55_30
theorem groupStats_184_55_30 : statsWU 184 55 30 = (127890, 13469456, 4558162, 1691598594) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_184_55_30

def baseRank_56_24 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData684
def tailRank_56_24 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData26
theorem rank_eq_56_24 : buildWUTables 56 24 = (baseRank_56_24, tailRank_56_24) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_56_24
theorem groupStats_180_56_24 : statsWU 180 56 24 = (126225, 13068550, 4533500, 1608235750) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_180_56_24

def baseRank_56_25 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData685
def tailRank_56_25 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData32
theorem rank_eq_56_25 : buildWUTables 56 25 = (baseRank_56_25, tailRank_56_25) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_56_25
private theorem baseStats_56_25 : tailBase 56 25 = (23296, 907920, 743860, 38404080) := by decide +kernel
private theorem plateStats_56_25 : tailPlate 56 25 = (832, 30771) := by decide +kernel
theorem groupStats_179_56_25 : statsWU 179 56 25 = (126464, 13030160, 4559464, 1594951280) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_179_56_25
theorem groupStats_180_56_25 : statsWU 180 56 25 = (127296, 13179920, 4590235, 1621908080) :=
  statsWU_of_cached (by decide) baseStats_56_25 plateStats_56_25 (by decide +kernel)
theorem groupStats_181_56_25 : statsWU 181 56 25 = (128128, 13330512, 4621006, 1649165232) :=
  statsWU_of_cached (by decide) baseStats_56_25 plateStats_56_25 (by decide +kernel)
theorem groupStats_183_56_25 : statsWU 183 56 25 = (129792, 13634192, 4682548, 1704587248) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_183_56_25

def baseRank_56_26 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData686
def tailRank_56_26 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData39
theorem rank_eq_56_26 : buildWUTables 56 26 = (baseRank_56_26, tailRank_56_26) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_56_26
theorem groupStats_171_56_26 : statsWU 171 56 26 = (120528, 11933667, 4352166, 1398281877) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_171_56_26
theorem groupStats_179_56_26 : statsWU 179 56 26 = (127224, 13108815, 4600494, 1604555505) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_179_56_26

def baseRank_56_27 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData687
def tailRank_56_27 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData45
theorem rank_eq_56_27 : buildWUTables 56 27 = (baseRank_56_27, tailRank_56_27) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_56_27
theorem groupStats_179_56_27 : statsWU 179 56 27 = (127680, 13156010, 4625572, 1610318150) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_179_56_27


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

def baseRank_56_28 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData688
def tailRank_56_28 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData51
theorem rank_eq_56_28 : buildWUTables 56 28 = (baseRank_56_28, tailRank_56_28) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_56_28
theorem groupStats_179_56_28 : statsWU 179 56 28 = (127832, 13171742, 4634084, 1612239050) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_179_56_28

def baseRank_56_29 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData688
def tailRank_56_29 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData51
theorem rank_eq_56_29 : buildWUTables 56 29 = (baseRank_56_29, tailRank_56_29) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_56_29
theorem groupStats_179_56_29 : statsWU 179 56 29 = (127832, 13171742, 4634084, 1612239050) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_179_56_29

def baseRank_56_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData688
def tailRank_56_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData51
theorem rank_eq_56_30 : buildWUTables 56 30 = (baseRank_56_30, tailRank_56_30) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_56_30
theorem groupStats_179_56_30 : statsWU 179 56 30 = (127832, 13171742, 4634084, 1612239050) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_179_56_30

def baseRank_57_24 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData689
def tailRank_57_24 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData27
theorem rank_eq_57_24 : buildWUTables 57 24 = (baseRank_57_24, tailRank_57_24) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_57_24
private theorem baseStats_57_24 : tailBase 57 24 = (24225, 960500, 781000, 41352500) := by decide +kernel
private theorem plateStats_57_24 : tailPlate 57 24 = (850, 31825) := by decide +kernel
theorem groupStats_163_57_24 : statsWU 163 57 24 = (115175, 10965000, 4186275, 1228613800) :=
  statsWU_of_cached (by decide) baseStats_57_24 plateStats_57_24 (by decide +kernel)
theorem groupStats_175_57_24 : statsWU 175 57 24 = (125375, 12693900, 4568175, 1521783900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_175_57_24

def baseRank_57_25 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData690
def tailRank_57_25 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData33
theorem rank_eq_57_25 : buildWUTables 57 25 = (baseRank_57_25, tailRank_57_25) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_57_25
theorem groupStats_162_57_25 : statsWU 162 57 25 = (115401, 10928918, 4211974, 1217413054) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_162_57_25
theorem groupStats_175_57_25 : statsWU 175 57 25 = (126555, 12813944, 4631263, 1536138604) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_175_57_25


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

def baseRank_57_26 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData691
def tailRank_57_26 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData40
theorem rank_eq_57_26 : buildWUTables 57 26 = (baseRank_57_26, tailRank_57_26) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_57_26
private theorem baseStats_57_26 : tailBase 57 26 = (24624, 977328, 802458, 42090048) := by decide +kernel
private theorem plateStats_57_26 : tailPlate 57 26 = (864, 32580) := by decide +kernel
theorem groupStats_160_57_26 : statsWU 160 57 26 = (114480, 10726704, 4190778, 1180880064) :=
  statsWU_of_cached (by decide) baseStats_57_26 plateStats_57_26 (by decide +kernel)
theorem groupStats_161_57_26 : statsWU 161 57 26 = (115344, 10865808, 4223358, 1203275808) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_161_57_26
theorem groupStats_174_57_26 : statsWU 174 57 26 = (126576, 12752784, 4646898, 1520445024) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_174_57_26

def baseRank_57_27 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData692
def tailRank_57_27 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData46
theorem rank_eq_57_27 : buildWUTables 57 27 = (baseRank_57_27, tailRank_57_27) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_57_27
private theorem baseStats_57_27 : tailBase 57 27 = (24738, 982142, 808780, 42301112) := by decide +kernel
private theorem plateStats_57_27 : tailPlate 57 27 = (868, 32802) := by decide +kernel
theorem groupStats_160_57_27 : statsWU 160 57 27 = (115010, 10776654, 4220188, 1186363304) :=
  statsWU_of_cached (by decide) baseStats_57_27 plateStats_57_27 (by decide +kernel)
theorem groupStats_161_57_27 : statsWU 161 57 27 = (115878, 10916402, 4252990, 1208862732) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_161_57_27
theorem groupStats_174_57_27 : statsWU 174 57 27 = (127162, 12812114, 4679416, 1527500324) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_174_57_27

def baseRank_57_28 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData693
def tailRank_57_28 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData52
theorem rank_eq_57_28 : buildWUTables 57 28 = (baseRank_57_28, tailRank_57_28) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_57_28
theorem groupStats_160_57_28 : statsWU 160 57 28 = (115275, 10801630, 4235160, 1189104980) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_160_57_28
theorem groupStats_161_57_28 : statsWU 161 57 28 = (116145, 10941700, 4268075, 1211656250) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_161_57_28
theorem groupStats_174_57_28 : statsWU 174 57 28 = (127455, 12841780, 4695970, 1531028030) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_174_57_28

def baseRank_57_29 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData693
def tailRank_57_29 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData52
theorem rank_eq_57_29 : buildWUTables 57 29 = (baseRank_57_29, tailRank_57_29) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_57_29
theorem groupStats_160_57_29 : statsWU 160 57 29 = (115275, 10801630, 4235160, 1189104980) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_160_57_29
theorem groupStats_161_57_29 : statsWU 161 57 29 = (116145, 10941700, 4268075, 1211656250) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_161_57_29
theorem groupStats_174_57_29 : statsWU 174 57 29 = (127455, 12841780, 4695970, 1531028030) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_174_57_29

def baseRank_57_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData693
def tailRank_57_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData52
theorem rank_eq_57_30 : buildWUTables 57 30 = (baseRank_57_30, tailRank_57_30) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_57_30
theorem groupStats_160_57_30 : statsWU 160 57 30 = (115275, 10801630, 4235160, 1189104980) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_160_57_30
theorem groupStats_161_57_30 : statsWU 161 57 30 = (116145, 10941700, 4268075, 1211656250) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_161_57_30
theorem groupStats_174_57_30 : statsWU 174 57 30 = (127455, 12841780, 4695970, 1531028030) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_174_57_30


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

def baseRank_58_25 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData694
def tailRank_58_25 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData34
theorem rank_eq_58_25 : buildWUTables 58 25 = (baseRank_58_25, tailRank_58_25) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_58_25
theorem groupStats_160_58_25 : statsWU 160 58 25 = (116688, 10959611, 4321642, 1207632179) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_160_58_25
theorem groupStats_161_58_25 : statsWU 161 58 25 = (117572, 11101935, 4355403, 1230546343) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_161_58_25
theorem groupStats_162_58_25 : statsWU 162 58 25 = (118456, 11245143, 4389164, 1253746039) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_162_58_25
theorem groupStats_170_58_25 : statsWU 170 58 25 = (125528, 12422631, 4659252, 1449834919) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_170_58_25
theorem groupStats_180_58_25 : statsWU 180 58 25 = (134368, 13974051, 4996862, 1722182059) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_180_58_25

def baseRank_58_26 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData695
def tailRank_58_26 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData41
theorem rank_eq_58_26 : buildWUTables 58 26 = (baseRank_58_26, tailRank_58_26) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_58_26
theorem groupStats_160_58_26 : statsWU 160 58 26 = (117612, 11046915, 4372434, 1217224503) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_160_58_26
theorem groupStats_161_58_26 : statsWU 161 58 26 = (118503, 11190366, 4406580, 1240320114) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_161_58_26
theorem groupStats_170_58_26 : statsWU 170 58 26 = (126522, 12521520, 4713894, 1461345138) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_170_58_26

def baseRank_58_27 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData696
def tailRank_58_27 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData47
theorem rank_eq_58_27 : buildWUTables 58 27 = (baseRank_58_27, tailRank_58_27) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_58_27
theorem groupStats_160_58_27 : statsWU 160 58 27 = (118272, 11109280, 4409384, 1224076448) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_160_58_27
theorem groupStats_161_58_27 : statsWU 161 58 27 = (119168, 11253536, 4443810, 1247301664) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_161_58_27
theorem groupStats_169_58_27 : statsWU 169 58 27 = (126336, 12439840, 4719218, 1443672608) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_169_58_27
theorem groupStats_170_58_27 : statsWU 170 58 27 = (127232, 12592160, 4753644, 1469567008) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_170_58_27
theorem groupStats_209_58_27 : statsWU 209 58 27 = (162176, 19231520, 6096258, 2735471648) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_209_58_27

def baseRank_58_28 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData697
def tailRank_58_28 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData53
theorem rank_eq_58_28 : buildWUTables 58 28 = (baseRank_58_28, tailRank_58_28) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_58_28
private theorem baseStats_58_28 : tailBase 58 28 = (26071, 1053628, 868463, 46187024) := by decide +kernel
private theorem plateStats_58_28 : tailPlate 58 28 = (899, 34597) := by decide +kernel
theorem groupStats_160_58_28 : statsWU 160 58 28 = (118668, 11146701, 4431954, 1228187729) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_160_58_28
theorem groupStats_161_58_28 : statsWU 161 58 28 = (119567, 11291440, 4466551, 1251490708) :=
  statsWU_of_cached (by decide) baseStats_58_28 plateStats_58_28 (by decide +kernel)
theorem groupStats_169_58_28 : statsWU 169 58 28 = (126759, 12481716, 4743327, 1448519144) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_169_58_28
theorem groupStats_170_58_28 : statsWU 170 58 28 = (127658, 12634546, 4777924, 1474500244) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_170_58_28

def baseRank_58_29 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData698
def tailRank_58_29 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData61
theorem rank_eq_58_29 : buildWUTables 58 29 = (baseRank_58_29, tailRank_58_29) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_58_29
private theorem baseStats_58_29 : tailBase 58 29 = (26100, 1054875, 870145, 46242675) := by decide +kernel
private theorem plateStats_58_29 : tailPlate 58 29 = (900, 34655) := by decide +kernel
theorem groupStats_160_58_29 : statsWU 160 58 29 = (118800, 11159175, 4439610, 1229558175) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_160_58_29
theorem groupStats_161_58_29 : statsWU 161 58 29 = (119700, 11304075, 4474265, 1252887075) :=
  statsWU_of_cached (by decide) baseStats_58_29 plateStats_58_29 (by decide +kernel)
theorem groupStats_169_58_29 : statsWU 169 58 29 = (126900, 12495675, 4751505, 1450134675) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_169_58_29
theorem groupStats_170_58_29 : statsWU 170 58 29 = (127800, 12648675, 4786160, 1476144675) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_170_58_29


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

def baseRank_58_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData698
def tailRank_58_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData61
theorem rank_eq_58_30 : buildWUTables 58 30 = (baseRank_58_30, tailRank_58_30) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_58_30
private theorem baseStats_58_30 : tailBase 58 30 = (26100, 1054875, 870145, 46242675) := by decide +kernel
private theorem plateStats_58_30 : tailPlate 58 30 = (900, 34655) := by decide +kernel
theorem groupStats_160_58_30 : statsWU 160 58 30 = (118800, 11159175, 4439610, 1229558175) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_160_58_30
theorem groupStats_161_58_30 : statsWU 161 58 30 = (119700, 11304075, 4474265, 1252887075) :=
  statsWU_of_cached (by decide) baseStats_58_30 plateStats_58_30 (by decide +kernel)
theorem groupStats_169_58_30 : statsWU 169 58 30 = (126900, 12495675, 4751505, 1450134675) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_169_58_30
theorem groupStats_170_58_30 : statsWU 170 58 30 = (127800, 12648675, 4786160, 1476144675) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_170_58_30

def baseRank_59_25 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData699
def tailRank_59_25 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData35
theorem rank_eq_59_25 : buildWUTables 59 25 = (baseRank_59_25, tailRank_59_25) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_59_25
theorem groupStats_165_59_25 : statsWU 165 59 25 = (124215, 12007905, 4673760, 1363451635) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_165_59_25
theorem groupStats_166_59_25 : statsWU 166 59 25 = (125125, 12158965, 4709055, 1388527595) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_166_59_25

def baseRank_59_26 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData700
def tailRank_59_26 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData42
theorem rank_eq_59_26 : buildWUTables 59 26 = (baseRank_59_26, tailRank_59_26) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_59_26
theorem groupStats_141_59_26 : statsWU 141 59 26 = (103275, 8732169, 3876588, 855294327) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_141_59_26
theorem groupStats_142_59_26 : statsWU 142 59 26 = (104193, 8862525, 3912327, 873804879) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_142_59_26
theorem groupStats_143_59_26 : statsWU 143 59 26 = (105111, 8993799, 3948066, 892577061) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_59_26
theorem groupStats_144_59_26 : statsWU 144 59 26 = (106029, 9125991, 3983805, 911612709) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_59_26
theorem groupStats_145_59_26 : statsWU 145 59 26 = (106947, 9259101, 4019544, 930913659) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_145_59_26
theorem groupStats_165_59_26 : statsWU 165 59 26 = (125307, 12114081, 4734324, 1375473519) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_165_59_26

def baseRank_59_27 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData701
def tailRank_59_27 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData48
theorem rank_eq_59_27 : buildWUTables 59 27 = (baseRank_59_27, tailRank_59_27) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_59_27
private theorem baseStats_59_27 : tailBase 59 27 = (27258, 1120504, 920234, 49970074) := by decide +kernel
private theorem plateStats_59_27 : tailPlate 59 27 = (924, 36078) := by decide +kernel
theorem groupStats_141_59_27 : statsWU 141 59 27 = (103950, 8789704, 3914708, 860911282) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_141_59_27
theorem groupStats_142_59_27 : statsWU 142 59 27 = (104874, 8920912, 3950786, 879542818) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_142_59_27
theorem groupStats_143_59_27 : statsWU 143 59 27 = (105798, 9053044, 3986864, 898437694) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_59_27
theorem groupStats_144_59_27 : statsWU 144 59 27 = (106722, 9186100, 4022942, 917597758) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_59_27
theorem groupStats_145_59_27 : statsWU 145 59 27 = (107646, 9320080, 4059020, 937024858) :=
  statsWU_of_cached (by decide) baseStats_59_27 plateStats_59_27 (by decide +kernel)
theorem groupStats_164_59_27 : statsWU 164 59 27 = (125202, 12041260, 4744502, 1359334438) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_164_59_27
theorem groupStats_165_59_27 : statsWU 165 59 27 = (126126, 12193720, 4780580, 1384490338) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_165_59_27
theorem groupStats_189_59_27 : statsWU 189 59 27 = (148302, 16129960, 5646452, 2084235538) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_189_59_27
theorem groupStats_190_59_27 : statsWU 190 59 27 = (149226, 16305520, 5682530, 2117591938) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_190_59_27
theorem groupStats_191_59_27 : statsWU 191 59 27 = (150150, 16482004, 5718608, 2151300382) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_191_59_27
theorem groupStats_192_59_27 : statsWU 192 59 27 = (151074, 16659412, 5754686, 2185362718) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_192_59_27
theorem groupStats_193_59_27 : statsWU 193 59 27 = (151998, 16837744, 5790764, 2219780794) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_193_59_27
theorem groupStats_194_59_27 : statsWU 194 59 27 = (152922, 17017000, 5826842, 2254556458) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_194_59_27

def baseRank_59_28 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData702
def tailRank_59_28 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData54
theorem rank_eq_59_28 : buildWUTables 59 28 = (baseRank_59_28, tailRank_59_28) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_59_28
theorem groupStats_141_59_28 : statsWU 141 59 28 = (104400, 8828064, 3940578, 864656112) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_141_59_28
theorem groupStats_142_59_28 : statsWU 142 59 28 = (105328, 8959840, 3976886, 883368304) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_142_59_28
theorem groupStats_143_59_28 : statsWU 143 59 28 = (106256, 9092544, 4013194, 902344976) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_59_28
theorem groupStats_144_59_28 : statsWU 144 59 28 = (107184, 9226176, 4049502, 921587984) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_59_28
theorem groupStats_164_59_28 : statsWU 164 59 28 = (125744, 12093696, 4775662, 1365236944) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_164_59_28
theorem groupStats_165_59_28 : statsWU 165 59 28 = (126672, 12246816, 4811970, 1390501744) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_165_59_28
theorem groupStats_189_59_28 : statsWU 189 59 28 = (148944, 16200096, 5683362, 2093276144) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_189_59_28
theorem groupStats_190_59_28 : statsWU 190 59 28 = (149872, 16376416, 5719670, 2126776944) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_190_59_28
theorem groupStats_191_59_28 : statsWU 191 59 28 = (150800, 16553664, 5755978, 2160631312) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_191_59_28
theorem groupStats_192_59_28 : statsWU 192 59 28 = (151728, 16731840, 5792286, 2194841104) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_192_59_28
theorem groupStats_193_59_28 : statsWU 193 59 28 = (152656, 16910944, 5828594, 2229408176) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_193_59_28
theorem groupStats_207_59_28 : statsWU 207 59 28 = (165648, 19515840, 6336906, 2751900944) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_207_59_28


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

def baseRank_59_29 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData703
def tailRank_59_29 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData62
theorem rank_eq_59_29 : buildWUTables 59 29 = (baseRank_59_29, tailRank_59_29) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_59_29
private theorem baseStats_59_29 : tailBase 59 29 = (27435, 1128245, 930465, 50321525) := by decide +kernel
private theorem plateStats_59_29 : tailPlate 59 29 = (930, 36425) := by decide +kernel
theorem groupStats_141_59_29 : statsWU 141 59 29 = (104625, 8847245, 3953740, 866528585) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_141_59_29
theorem groupStats_142_59_29 : statsWU 142 59 29 = (105555, 8979305, 3990165, 885281105) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_142_59_29
theorem groupStats_143_59_29 : statsWU 143 59 29 = (106485, 9112295, 4026590, 904298675) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_59_29
theorem groupStats_144_59_29 : statsWU 144 59 29 = (107415, 9246215, 4063015, 923583155) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_59_29
theorem groupStats_164_59_29 : statsWU 164 59 29 = (126015, 12119915, 4791515, 1368188255) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_164_59_29
theorem groupStats_165_59_29 : statsWU 165 59 29 = (126945, 12273365, 4827940, 1393507505) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_165_59_29
theorem groupStats_189_59_29 : statsWU 189 59 29 = (149265, 16235165, 5702140, 2097796505) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_189_59_29
theorem groupStats_190_59_29 : statsWU 190 59 29 = (150195, 16411865, 5738565, 2131369505) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_190_59_29
theorem groupStats_191_59_29 : statsWU 191 59 29 = (151125, 16589495, 5774990, 2165296835) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_191_59_29
theorem groupStats_192_59_29 : statsWU 192 59 29 = (152055, 16768055, 5811415, 2199580355) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_192_59_29
theorem groupStats_193_59_29 : statsWU 193 59 29 = (152985, 16947545, 5847840, 2234221925) :=
  statsWU_of_cached (by decide) baseStats_59_29 plateStats_59_29 (by decide +kernel)

def baseRank_59_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData703
def tailRank_59_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData62
theorem rank_eq_59_30 : buildWUTables 59 30 = (baseRank_59_30, tailRank_59_30) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_59_30
private theorem baseStats_59_30 : tailBase 59 30 = (27435, 1128245, 930465, 50321525) := by decide +kernel
private theorem plateStats_59_30 : tailPlate 59 30 = (930, 36425) := by decide +kernel
theorem groupStats_141_59_30 : statsWU 141 59 30 = (104625, 8847245, 3953740, 866528585) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_141_59_30
theorem groupStats_142_59_30 : statsWU 142 59 30 = (105555, 8979305, 3990165, 885281105) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_142_59_30
theorem groupStats_143_59_30 : statsWU 143 59 30 = (106485, 9112295, 4026590, 904298675) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_59_30
theorem groupStats_144_59_30 : statsWU 144 59 30 = (107415, 9246215, 4063015, 923583155) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_59_30
theorem groupStats_164_59_30 : statsWU 164 59 30 = (126015, 12119915, 4791515, 1368188255) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_164_59_30
theorem groupStats_165_59_30 : statsWU 165 59 30 = (126945, 12273365, 4827940, 1393507505) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_165_59_30
theorem groupStats_189_59_30 : statsWU 189 59 30 = (149265, 16235165, 5702140, 2097796505) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_189_59_30
theorem groupStats_190_59_30 : statsWU 190 59 30 = (150195, 16411865, 5738565, 2131369505) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_190_59_30
theorem groupStats_191_59_30 : statsWU 191 59 30 = (151125, 16589495, 5774990, 2165296835) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_191_59_30
theorem groupStats_192_59_30 : statsWU 192 59 30 = (152055, 16768055, 5811415, 2199580355) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_192_59_30
theorem groupStats_193_59_30 : statsWU 193 59 30 = (152985, 16947545, 5847840, 2234221925) :=
  statsWU_of_cached (by decide) baseStats_59_30 plateStats_59_30 (by decide +kernel)

def baseRank_59_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData703
def tailRank_59_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData62
theorem rank_eq_59_31 : buildWUTables 59 31 = (baseRank_59_31, tailRank_59_31) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_59_31
private theorem baseStats_59_31 : tailBase 59 31 = (27435, 1128245, 930465, 50321525) := by decide +kernel
private theorem plateStats_59_31 : tailPlate 59 31 = (930, 36425) := by decide +kernel
theorem groupStats_141_59_31 : statsWU 141 59 31 = (104625, 8847245, 3953740, 866528585) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_141_59_31
theorem groupStats_142_59_31 : statsWU 142 59 31 = (105555, 8979305, 3990165, 885281105) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_142_59_31
theorem groupStats_143_59_31 : statsWU 143 59 31 = (106485, 9112295, 4026590, 904298675) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_59_31
theorem groupStats_144_59_31 : statsWU 144 59 31 = (107415, 9246215, 4063015, 923583155) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_59_31
theorem groupStats_189_59_31 : statsWU 189 59 31 = (149265, 16235165, 5702140, 2097796505) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_189_59_31
theorem groupStats_190_59_31 : statsWU 190 59 31 = (150195, 16411865, 5738565, 2131369505) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_190_59_31
theorem groupStats_191_59_31 : statsWU 191 59 31 = (151125, 16589495, 5774990, 2165296835) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_191_59_31
theorem groupStats_192_59_31 : statsWU 192 59 31 = (152055, 16768055, 5811415, 2199580355) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_192_59_31
theorem groupStats_193_59_31 : statsWU 193 59 31 = (152985, 16947545, 5847840, 2234221925) :=
  statsWU_of_cached (by decide) baseStats_59_31 plateStats_59_31 (by decide +kernel)

def baseRank_59_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData703
def tailRank_59_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData62
theorem rank_eq_59_32 : buildWUTables 59 32 = (baseRank_59_32, tailRank_59_32) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_59_32
private theorem baseStats_59_32 : tailBase 59 32 = (27435, 1128245, 930465, 50321525) := by decide +kernel
private theorem plateStats_59_32 : tailPlate 59 32 = (930, 36425) := by decide +kernel
theorem groupStats_189_59_32 : statsWU 189 59 32 = (149265, 16235165, 5702140, 2097796505) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_189_59_32
theorem groupStats_190_59_32 : statsWU 190 59 32 = (150195, 16411865, 5738565, 2131369505) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_190_59_32
theorem groupStats_191_59_32 : statsWU 191 59 32 = (151125, 16589495, 5774990, 2165296835) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_191_59_32
theorem groupStats_192_59_32 : statsWU 192 59 32 = (152055, 16768055, 5811415, 2199580355) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_192_59_32
theorem groupStats_193_59_32 : statsWU 193 59 32 = (152985, 16947545, 5847840, 2234221925) :=
  statsWU_of_cached (by decide) baseStats_59_32 plateStats_59_32 (by decide +kernel)

def baseRank_59_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData703
def tailRank_59_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData62
theorem rank_eq_59_33 : buildWUTables 59 33 = (baseRank_59_33, tailRank_59_33) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_59_33
private theorem baseStats_59_33 : tailBase 59 33 = (27435, 1128245, 930465, 50321525) := by decide +kernel
private theorem plateStats_59_33 : tailPlate 59 33 = (930, 36425) := by decide +kernel
theorem groupStats_189_59_33 : statsWU 189 59 33 = (149265, 16235165, 5702140, 2097796505) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_189_59_33
theorem groupStats_190_59_33 : statsWU 190 59 33 = (150195, 16411865, 5738565, 2131369505) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_190_59_33
theorem groupStats_191_59_33 : statsWU 191 59 33 = (151125, 16589495, 5774990, 2165296835) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_191_59_33
theorem groupStats_192_59_33 : statsWU 192 59 33 = (152055, 16768055, 5811415, 2199580355) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_192_59_33
theorem groupStats_193_59_33 : statsWU 193 59 33 = (152985, 16947545, 5847840, 2234221925) :=
  statsWU_of_cached (by decide) baseStats_59_33 plateStats_59_33 (by decide +kernel)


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

def baseRank_60_27 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData704
def tailRank_60_27 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData49
theorem rank_eq_60_27 : buildWUTables 60 27 = (baseRank_60_27, tailRank_60_27) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_60_27
private theorem baseStats_60_27 : tailBase 60 27 = (28560, 1194046, 978992, 54159994) := by decide +kernel
private theorem plateStats_60_27 : tailPlate 60 27 = (952, 37758) := by decide +kernel
theorem groupStats_141_60_27 : statsWU 141 60 27 = (106624, 9039478, 4075148, 886361266) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_141_60_27
theorem groupStats_142_60_27 : statsWU 142 60 27 = (107576, 9174662, 4112906, 905557394) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_142_60_27
theorem groupStats_143_60_27 : statsWU 143 60 27 = (108528, 9310798, 4150664, 925024842) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_60_27
theorem groupStats_144_60_27 : statsWU 144 60 27 = (109480, 9447886, 4188422, 944765514) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_60_27
theorem groupStats_145_60_27 : statsWU 145 60 27 = (110432, 9585926, 4226180, 964781314) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_145_60_27
theorem groupStats_168_60_27 : statsWU 168 60 27 = (132328, 13023598, 5094614, 1505459242) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_168_60_27
theorem groupStats_169_60_27 : statsWU 169 60 27 = (133280, 13184486, 5132372, 1532649314) :=
  statsWU_of_cached (by decide) baseStats_60_27 plateStats_60_27 (by decide +kernel)
theorem groupStats_189_60_27 : statsWU 189 60 27 = (152320, 16602166, 5887532, 2146755954) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_189_60_27
theorem groupStats_191_60_27 : statsWU 191 60 27 = (154224, 16964878, 5963048, 2215853066) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_191_60_27

def baseRank_60_28 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData705
def tailRank_60_28 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData55
theorem rank_eq_60_28 : buildWUTables 60 28 = (baseRank_60_28, tailRank_60_28) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_60_28
theorem groupStats_141_60_28 : statsWU 141 60 28 = (107184, 9087353, 4107618, 891040051) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_141_60_28
theorem groupStats_142_60_28 : statsWU 142 60 28 = (108141, 9223247, 4145666, 910336999) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_142_60_28
theorem groupStats_143_60_28 : statsWU 143 60 28 = (109098, 9360098, 4183714, 929906692) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_60_28
theorem groupStats_144_60_28 : statsWU 144 60 28 = (110055, 9497906, 4221762, 949751044) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_60_28
theorem groupStats_145_60_28 : statsWU 145 60 28 = (111012, 9636671, 4259810, 969871969) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_145_60_28
theorem groupStats_167_60_28 : statsWU 167 60 28 = (132066, 12931622, 5096866, 1486379224) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_167_60_28
theorem groupStats_168_60_28 : statsWU 168 60 28 = (133023, 13092398, 5134914, 1513389592) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_168_60_28

def baseRank_60_29 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData706
def tailRank_60_29 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData63
theorem rank_eq_60_29 : buildWUTables 60 29 = (baseRank_60_29, tailRank_60_29) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_60_29
theorem groupStats_141_60_29 : statsWU 141 60 29 = (107520, 9116080, 4127440, 893847440) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_141_60_29
theorem groupStats_142_60_29 : statsWU 142 60 29 = (108480, 9252400, 4165665, 913204880) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_142_60_29
theorem groupStats_143_60_29 : statsWU 143 60 29 = (109440, 9389680, 4203890, 932835920) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_60_29
theorem groupStats_144_60_29 : statsWU 144 60 29 = (110400, 9527920, 4242115, 952742480) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_60_29
theorem groupStats_145_60_29 : statsWU 145 60 29 = (111360, 9667120, 4280340, 972926480) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_145_60_29
theorem groupStats_167_60_29 : statsWU 167 60 29 = (132480, 12972400, 5121290, 1491052880) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_167_60_29
theorem groupStats_168_60_29 : statsWU 168 60 29 = (133440, 13133680, 5159515, 1518147920) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_168_60_29

def baseRank_60_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData707
def tailRank_60_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData70
theorem rank_eq_60_30 : buildWUTables 60 30 = (baseRank_60_30, tailRank_60_30) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_60_30
theorem groupStats_141_60_30 : statsWU 141 60 30 = (107632, 9125656, 4134160, 894783256) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_141_60_30
theorem groupStats_142_60_30 : statsWU 142 60 30 = (108593, 9262118, 4172445, 914160860) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_142_60_30
theorem groupStats_143_60_30 : statsWU 143 60 30 = (109554, 9399541, 4210730, 933812349) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_60_30
theorem groupStats_144_60_30 : statsWU 144 60 30 = (110515, 9537925, 4249015, 953739645) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_60_30
theorem groupStats_145_60_30 : statsWU 145 60 30 = (111476, 9677270, 4287300, 973944670) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_145_60_30
theorem groupStats_167_60_30 : statsWU 167 60 30 = (132618, 12985993, 5129570, 1492610785) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_167_60_30
theorem groupStats_168_60_30 : statsWU 168 60 30 = (133579, 13147441, 5167855, 1519734049) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_168_60_30

def baseRank_60_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData707
def tailRank_60_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData70
theorem rank_eq_60_31 : buildWUTables 60 31 = (baseRank_60_31, tailRank_60_31) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_60_31
theorem groupStats_141_60_31 : statsWU 141 60 31 = (107632, 9125656, 4134160, 894783256) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_141_60_31
theorem groupStats_142_60_31 : statsWU 142 60 31 = (108593, 9262118, 4172445, 914160860) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_142_60_31
theorem groupStats_143_60_31 : statsWU 143 60 31 = (109554, 9399541, 4210730, 933812349) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_60_31
theorem groupStats_144_60_31 : statsWU 144 60 31 = (110515, 9537925, 4249015, 953739645) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_60_31
theorem groupStats_145_60_31 : statsWU 145 60 31 = (111476, 9677270, 4287300, 973944670) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_145_60_31
theorem groupStats_167_60_31 : statsWU 167 60 31 = (132618, 12985993, 5129570, 1492610785) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_167_60_31
theorem groupStats_168_60_31 : statsWU 168 60 31 = (133579, 13147441, 5167855, 1519734049) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_168_60_31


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

def baseRank_60_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData707
def tailRank_60_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData70
theorem rank_eq_60_32 : buildWUTables 60 32 = (baseRank_60_32, tailRank_60_32) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_60_32
theorem groupStats_167_60_32 : statsWU 167 60 32 = (132618, 12985993, 5129570, 1492610785) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_167_60_32
theorem groupStats_168_60_32 : statsWU 168 60 32 = (133579, 13147441, 5167855, 1519734049) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_168_60_32

def baseRank_60_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData707
def tailRank_60_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData70
theorem rank_eq_60_33 : buildWUTables 60 33 = (baseRank_60_33, tailRank_60_33) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_60_33
theorem groupStats_167_60_33 : statsWU 167 60 33 = (132618, 12985993, 5129570, 1492610785) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_167_60_33
theorem groupStats_168_60_33 : statsWU 168 60 33 = (133579, 13147441, 5167855, 1519734049) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_168_60_33

def baseRank_61_27 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData708
def tailRank_61_27 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData50
theorem rank_eq_61_27 : buildWUTables 61 27 = (baseRank_61_27, tailRank_61_27) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_61_27
theorem groupStats_141_61_27 : statsWU 141 61 27 = (109270, 9287950, 4236554, 911748880) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_141_61_27
theorem groupStats_142_61_27 : statsWU 142 61 27 = (110250, 9427110, 4276020, 931509600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_142_61_27
theorem groupStats_143_61_27 : statsWU 143 61 27 = (111230, 9567250, 4315486, 951549620) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_61_27
theorem groupStats_144_61_27 : statsWU 144 61 27 = (112210, 9708370, 4354952, 971870900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_61_27
theorem groupStats_145_61_27 : statsWU 145 61 27 = (113190, 9850470, 4394418, 992475400) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_145_61_27
theorem groupStats_146_61_27 : statsWU 146 61 27 = (114170, 9993550, 4433884, 1013365080) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_146_61_27
theorem groupStats_168_61_27 : statsWU 168 61 27 = (135730, 13389250, 5302136, 1549055620) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_168_61_27
theorem groupStats_169_61_27 : statsWU 169 61 27 = (136710, 13554870, 5341602, 1577045400) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_169_61_27

def baseRank_61_28 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData709
def tailRank_61_28 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData56
theorem rank_eq_61_28 : buildWUTables 61 28 = (baseRank_61_28, tailRank_61_28) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_61_28
theorem groupStats_141_61_28 : statsWU 141 61 28 = (109939, 9345308, 4275673, 917360596) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_141_61_28
theorem groupStats_142_61_28 : statsWU 142 61 28 = (110925, 9485320, 4315490, 937242300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_142_61_28
theorem groupStats_143_61_28 : statsWU 143 61 28 = (111911, 9626318, 4355307, 957405014) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_61_28
theorem groupStats_144_61_28 : statsWU 144 61 28 = (112897, 9768302, 4395124, 977850710) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_61_28
theorem groupStats_145_61_28 : statsWU 145 61 28 = (113883, 9911272, 4434941, 998581360) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_145_61_28
theorem groupStats_146_61_28 : statsWU 146 61 28 = (114869, 10055228, 4474758, 1019598936) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_146_61_28
theorem groupStats_167_61_28 : statsWU 167 61 28 = (135575, 13306070, 5310915, 1530740350) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_167_61_28
theorem groupStats_168_61_28 : statsWU 168 61 28 = (136561, 13471718, 5350732, 1558569214) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_168_61_28
theorem groupStats_179_61_28 : statsWU 179 61 28 = (147407, 15358922, 5788719, 1887051170) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_179_61_28
theorem groupStats_214_61_28 : statsWU 214 61 28 = (181917, 22157392, 7182314, 3229869780) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_214_61_28

def baseRank_61_29 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData710
def tailRank_61_29 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData64
theorem rank_eq_61_29 : buildWUTables 61 29 = (baseRank_61_29, tailRank_61_29) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_61_29
theorem groupStats_141_61_29 : statsWU 141 61 29 = (110385, 9383550, 4302205, 921101940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_141_61_29
theorem groupStats_142_61_29 : statsWU 142 61 29 = (111375, 9524130, 4342260, 941064300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_142_61_29
theorem groupStats_143_61_29 : statsWU 143 61 29 = (112365, 9665700, 4382315, 961308810) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_61_29
theorem groupStats_144_61_29 : statsWU 144 61 29 = (113355, 9808260, 4422370, 981837450) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_61_29
theorem groupStats_145_61_29 : statsWU 145 61 29 = (114345, 9951810, 4462425, 1002652200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_145_61_29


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

def baseRank_61_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData711
def tailRank_61_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData71
theorem rank_eq_61_30 : buildWUTables 61 30 = (baseRank_61_30, tailRank_61_30) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_61_30
theorem groupStats_141_61_30 : statsWU 141 61 30 = (110608, 9402672, 4315696, 922972672) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_141_61_30
theorem groupStats_142_61_30 : statsWU 142 61 30 = (111600, 9543536, 4355872, 942975360) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_142_61_30
theorem groupStats_143_61_30 : statsWU 143 61 30 = (112592, 9685392, 4396048, 963260768) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_61_30
theorem groupStats_144_61_30 : statsWU 144 61 30 = (113584, 9828240, 4436224, 983830880) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_61_30
theorem groupStats_145_61_30 : statsWU 145 61 30 = (114576, 9972080, 4476400, 1004687680) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_145_61_30

def baseRank_61_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData711
def tailRank_61_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData71
theorem rank_eq_61_31 : buildWUTables 61 31 = (baseRank_61_31, tailRank_61_31) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_61_31
theorem groupStats_141_61_31 : statsWU 141 61 31 = (110608, 9402672, 4315696, 922972672) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_141_61_31
theorem groupStats_142_61_31 : statsWU 142 61 31 = (111600, 9543536, 4355872, 942975360) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_142_61_31
theorem groupStats_143_61_31 : statsWU 143 61 31 = (112592, 9685392, 4396048, 963260768) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_61_31
theorem groupStats_144_61_31 : statsWU 144 61 31 = (113584, 9828240, 4436224, 983830880) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_61_31
theorem groupStats_145_61_31 : statsWU 145 61 31 = (114576, 9972080, 4476400, 1004687680) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_145_61_31

def baseRank_62_28 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData356
def tailRank_62_28 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData57
theorem rank_eq_62_28 : buildWUTables 62 28 = (baseRank_62_28, tailRank_62_28) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_62_28
private theorem baseStats_62_28 : tailBase 62 28 = (31465, 1360100, 1115485, 63772450) := by decide +kernel
private theorem plateStats_62_28 : tailPlate 62 28 = (1015, 41615) := by decide +kernel
theorem groupStats_141_62_28 : statsWU 141 62 28 = (112665, 9601900, 4444685, 943615050) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_141_62_28
theorem groupStats_142_62_28 : statsWU 142 62 28 = (113680, 9746030, 4486300, 964081510) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_142_62_28
theorem groupStats_143_62_28 : statsWU 143 62 28 = (114695, 9891175, 4527915, 984837245) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_62_28
theorem groupStats_144_62_28 : statsWU 144 62 28 = (115710, 10037335, 4569530, 1005884285) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_62_28
theorem groupStats_145_62_28 : statsWU 145 62 28 = (116725, 10184510, 4611145, 1027224660) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_145_62_28
theorem groupStats_146_62_28 : statsWU 146 62 28 = (117740, 10332700, 4652760, 1048860400) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_146_62_28
theorem groupStats_179_62_28 : statsWU 179 62 28 = (151235, 15792385, 6026055, 1941825935) :=
  statsWU_of_cached (by decide) baseStats_62_28 plateStats_62_28 (by decide +kernel)
theorem groupStats_225_62_28 : statsWU 225 62 28 = (197925, 25247110, 7940345, 3864636860) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_225_62_28

def baseRank_62_29 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData357
def tailRank_62_29 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData65
theorem rank_eq_62_29 : buildWUTables 62 29 = (baseRank_62_29, tailRank_62_29) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_62_29
private theorem baseStats_62_29 : tailBase 62 29 = (31620, 1367225, 1124775, 64112525) := by decide +kernel
private theorem plateStats_62_29 : tailPlate 62 29 = (1020, 41915) := by decide +kernel
theorem groupStats_141_62_29 : statsWU 141 62 29 = (113220, 9649625, 4477975, 948289325) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_141_62_29
theorem groupStats_142_62_29 : statsWU 142 62 29 = (114240, 9794465, 4519890, 968856605) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_142_62_29
theorem groupStats_143_62_29 : statsWU 143 62 29 = (115260, 9940325, 4561805, 989714585) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_62_29
theorem groupStats_144_62_29 : statsWU 144 62 29 = (116280, 10087205, 4603720, 1010865305) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_62_29
theorem groupStats_145_62_29 : statsWU 145 62 29 = (117300, 10235105, 4645635, 1032310805) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_145_62_29
theorem groupStats_146_62_29 : statsWU 146 62 29 = (118320, 10384025, 4687550, 1054053125) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_146_62_29
theorem groupStats_180_62_29 : statsWU 180 62 29 = (153000, 16054205, 6112660, 1984465505) :=
  statsWU_of_cached (by decide) baseStats_62_29 plateStats_62_29 (by decide +kernel)
theorem groupStats_184_62_29 : statsWU 184 62 29 = (157080, 16798805, 6280320, 2120360105) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_184_62_29

def baseRank_62_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData358
def tailRank_62_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData72
theorem rank_eq_62_30 : buildWUTables 62 30 = (baseRank_62_30, tailRank_62_30) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_62_30
theorem groupStats_141_62_30 : statsWU 141 62 30 = (113553, 9678262, 4498286, 951094012) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_141_62_30
theorem groupStats_142_62_30 : statsWU 142 62 30 = (114576, 9823528, 4540384, 971721784) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_142_62_30
theorem groupStats_143_62_30 : statsWU 143 62 30 = (115599, 9969817, 4582482, 992641111) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_62_30
theorem groupStats_144_62_30 : statsWU 144 62 30 = (116622, 10117129, 4624580, 1013854039) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_62_30
theorem groupStats_145_62_30 : statsWU 145 62 30 = (117645, 10265464, 4666678, 1035362614) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_145_62_30
theorem groupStats_146_62_30 : statsWU 146 62 30 = (118668, 10414822, 4708776, 1057168882) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_146_62_30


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

def baseRank_62_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData359
def tailRank_62_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData78
theorem rank_eq_62_31 : buildWUTables 62 31 = (baseRank_62_31, tailRank_62_31) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_62_31
theorem groupStats_141_62_31 : statsWU 141 62 31 = (113664, 9687808, 4505168, 952028928) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_141_62_31
theorem groupStats_142_62_31 : statsWU 142 62 31 = (114688, 9833216, 4547328, 972676864) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_142_62_31
theorem groupStats_143_62_31 : statsWU 143 62 31 = (115712, 9979648, 4589488, 993616640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_62_31
theorem groupStats_144_62_31 : statsWU 144 62 31 = (116736, 10127104, 4631648, 1014850304) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_62_31
theorem groupStats_145_62_31 : statsWU 145 62 31 = (117760, 10275584, 4673808, 1036379904) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_145_62_31
theorem groupStats_146_62_31 : statsWU 146 62 31 = (118784, 10425088, 4715968, 1058207488) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_146_62_31

def baseRank_63_28 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData360
def tailRank_63_28 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData58
theorem rank_eq_63_28 : buildWUTables 63 28 = (baseRank_63_28, tailRank_63_28) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_63_28
theorem groupStats_141_63_28 : statsWU 141 63 28 = (115362, 9857100, 4614596, 969800658) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_141_63_28
theorem groupStats_142_63_28 : statsWU 142 63 28 = (116406, 10005348, 4658038, 990851874) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_142_63_28
theorem groupStats_143_63_28 : statsWU 143 63 28 = (117450, 10154640, 4701480, 1012200630) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_63_28
theorem groupStats_144_63_28 : statsWU 144 63 28 = (118494, 10304976, 4744922, 1033849014) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_63_28
theorem groupStats_145_63_28 : statsWU 145 63 28 = (119538, 10456356, 4788364, 1055799114) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_145_63_28
theorem groupStats_146_63_28 : statsWU 146 63 28 = (120582, 10608780, 4831806, 1078053018) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_146_63_28
theorem groupStats_147_63_28 : statsWU 147 63 28 = (121626, 10762248, 4875248, 1100612814) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_147_63_28
theorem groupStats_217_63_28 : statsWU 217 63 28 = (194706, 24099348, 7916188, 3564468474) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_217_63_28
theorem groupStats_228_63_28 : statsWU 228 63 28 = (206190, 26660280, 8394050, 4135671150) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_228_63_28

def baseRank_63_29 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData361
def tailRank_63_29 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData66
theorem rank_eq_63_29 : buildWUTables 63 29 = (baseRank_63_29, tailRank_63_29) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_63_29
theorem groupStats_141_63_29 : statsWU 141 63 29 = (116025, 9914275, 4654690, 975406775) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_141_63_29
theorem groupStats_142_63_29 : statsWU 142 63 29 = (117075, 10063375, 4698495, 996578975) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_142_63_29
theorem groupStats_143_63_29 : statsWU 143 63 29 = (118125, 10213525, 4742300, 1018050425) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_63_29
theorem groupStats_144_63_29 : statsWU 144 63 29 = (119175, 10364725, 4786105, 1039823225) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_63_29
theorem groupStats_145_63_29 : statsWU 145 63 29 = (120225, 10516975, 4829910, 1061899475) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_145_63_29
theorem groupStats_146_63_29 : statsWU 146 63 29 = (121275, 10670275, 4873715, 1084281275) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_146_63_29
theorem groupStats_147_63_29 : statsWU 147 63 29 = (122325, 10824625, 4917520, 1106970725) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_147_63_29
theorem groupStats_178_63_29 : statsWU 178 63 29 = (154875, 16130275, 6275475, 1974395675) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_178_63_29
theorem groupStats_230_63_29 : statsWU 230 63 29 = (209475, 27295975, 8553335, 4270079975) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_230_63_29
theorem groupStats_231_63_29 : statsWU 231 63 29 = (210525, 27538525, 8597140, 4326109025) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_231_63_29
theorem groupStats_232_63_29 : statsWU 232 63 29 = (211575, 27782125, 8640945, 4382624225) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_232_63_29
theorem groupStats_233_63_29 : statsWU 233 63 29 = (212625, 28026775, 8684750, 4439627675) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_233_63_29

def baseRank_63_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData362
def tailRank_63_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData73
theorem rank_eq_63_30 : buildWUTables 63 30 = (baseRank_63_30, tailRank_63_30) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_63_30
theorem groupStats_141_63_30 : statsWU 141 63 30 = (116467, 9952395, 4681868, 979144393) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_141_63_30
theorem groupStats_142_63_30 : statsWU 142 63 30 = (117521, 10102063, 4725919, 1000397249) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_142_63_30
theorem groupStats_143_63_30 : statsWU 143 63 30 = (118575, 10252785, 4769970, 1021950495) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_63_30
theorem groupStats_144_63_30 : statsWU 144 63 30 = (119629, 10404561, 4814021, 1043806239) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_63_30
theorem groupStats_145_63_30 : statsWU 145 63 30 = (120683, 10557391, 4858072, 1065966589) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_145_63_30
theorem groupStats_146_63_30 : statsWU 146 63 30 = (121737, 10711275, 4902123, 1088433653) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_146_63_30
theorem groupStats_147_63_30 : statsWU 147 63 30 = (122791, 10866213, 4946174, 1111209539) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_147_63_30
theorem groupStats_177_63_30 : statsWU 177 63 30 = (154411, 16004463, 6267704, 1948544029) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_177_63_30
theorem groupStats_230_63_30 : statsWU 230 63 30 = (210273, 27400311, 8602407, 4286368729) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_230_63_30
theorem groupStats_231_63_30 : statsWU 231 63 30 = (211327, 27643785, 8646458, 4342611223) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_231_63_30
theorem groupStats_232_63_30 : statsWU 232 63 30 = (212381, 27888313, 8690509, 4399341719) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_232_63_30
theorem groupStats_233_63_30 : statsWU 233 63 30 = (213435, 28133895, 8734560, 4456562325) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_233_63_30

def baseRank_63_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData363
def tailRank_63_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData79
theorem rank_eq_63_31 : buildWUTables 63 31 = (baseRank_63_31, tailRank_63_31) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_63_31
theorem groupStats_141_63_31 : statsWU 141 63 31 = (116688, 9971456, 4695680, 981013264) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_141_63_31
theorem groupStats_142_63_31 : statsWU 142 63 31 = (117744, 10121408, 4739856, 1002306448) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_142_63_31
theorem groupStats_143_63_31 : statsWU 143 63 31 = (118800, 10272416, 4784032, 1023900592) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_63_31
theorem groupStats_144_63_31 : statsWU 144 63 31 = (119856, 10424480, 4828208, 1045797808) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_63_31
theorem groupStats_145_63_31 : statsWU 145 63 31 = (120912, 10577600, 4872384, 1068000208) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_145_63_31
theorem groupStats_146_63_31 : statsWU 146 63 31 = (121968, 10731776, 4916560, 1090509904) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_146_63_31
theorem groupStats_147_63_31 : statsWU 147 63 31 = (123024, 10887008, 4960736, 1113329008) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_147_63_31
theorem groupStats_229_63_31 : statsWU 229 63 31 = (209616, 27209600, 8583168, 4238650768) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_229_63_31
theorem groupStats_230_63_31 : statsWU 230 63 31 = (210672, 27452480, 8627344, 4294513168) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_230_63_31
theorem groupStats_231_63_31 : statsWU 231 63 31 = (211728, 27696416, 8671520, 4350862384) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_231_63_31
theorem groupStats_232_63_31 : statsWU 232 63 31 = (212784, 27941408, 8715696, 4407700528) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_232_63_31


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

def baseRank_63_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData363
def tailRank_63_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData79
theorem rank_eq_63_32 : buildWUTables 63 32 = (baseRank_63_32, tailRank_63_32) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_63_32
theorem groupStats_229_63_32 : statsWU 229 63 32 = (209616, 27209600, 8583168, 4238650768) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_229_63_32
theorem groupStats_230_63_32 : statsWU 230 63 32 = (210672, 27452480, 8627344, 4294513168) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_230_63_32
theorem groupStats_231_63_32 : statsWU 231 63 32 = (211728, 27696416, 8671520, 4350862384) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_231_63_32
theorem groupStats_232_63_32 : statsWU 232 63 32 = (212784, 27941408, 8715696, 4407700528) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_232_63_32

def baseRank_63_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData363
def tailRank_63_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData79
theorem rank_eq_63_33 : buildWUTables 63 33 = (baseRank_63_33, tailRank_63_33) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_63_33
theorem groupStats_229_63_33 : statsWU 229 63 33 = (209616, 27209600, 8583168, 4238650768) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_229_63_33
theorem groupStats_230_63_33 : statsWU 230 63 33 = (210672, 27452480, 8627344, 4294513168) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_230_63_33
theorem groupStats_231_63_33 : statsWU 231 63 33 = (211728, 27696416, 8671520, 4350862384) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_231_63_33
theorem groupStats_232_63_33 : statsWU 232 63 33 = (212784, 27941408, 8715696, 4407700528) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_232_63_33

def baseRank_63_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData363
def tailRank_63_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData79
theorem rank_eq_63_34 : buildWUTables 63 34 = (baseRank_63_34, tailRank_63_34) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_63_34
theorem groupStats_229_63_34 : statsWU 229 63 34 = (209616, 27209600, 8583168, 4238650768) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_229_63_34

def baseRank_63_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData363
def tailRank_63_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData79
theorem rank_eq_63_35 : buildWUTables 63 35 = (baseRank_63_35, tailRank_63_35) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_63_35
theorem groupStats_229_63_35 : statsWU 229 63 35 = (209616, 27209600, 8583168, 4238650768) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_229_63_35

def baseRank_64_28 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData364
def tailRank_64_28 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData59
theorem rank_eq_64_28 : buildWUTables 64 28 = (baseRank_64_28, tailRank_64_28) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_64_28
theorem groupStats_174_64_28 : statsWU 174 64 28 = (153439, 15705501, 6280182, 1883075299) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_174_64_28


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

def baseRank_64_29 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData365
def tailRank_64_29 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData67
theorem rank_eq_64_29 : buildWUTables 64 29 = (baseRank_64_29, tailRank_64_29) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_64_29
theorem groupStats_141_64_29 : statsWU 141 64 29 = (118800, 10177470, 4832290, 1002451410) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_141_64_29
theorem groupStats_142_64_29 : statsWU 142 64 29 = (119880, 10330830, 4878015, 1024228530) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_142_64_29
theorem groupStats_143_64_29 : statsWU 143 64 29 = (120960, 10485270, 4923740, 1046313450) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_64_29
theorem groupStats_144_64_29 : statsWU 144 64 29 = (122040, 10640790, 4969465, 1068708330) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_64_29
theorem groupStats_145_64_29 : statsWU 145 64 29 = (123120, 10797390, 5015190, 1091415330) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_145_64_29
theorem groupStats_146_64_29 : statsWU 146 64 29 = (124200, 10955070, 5060915, 1114436610) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_146_64_29
theorem groupStats_147_64_29 : statsWU 147 64 29 = (125280, 11113830, 5106640, 1137774330) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_147_64_29
theorem groupStats_148_64_29 : statsWU 148 64 29 = (126360, 11273670, 5152365, 1161430650) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_148_64_29
theorem groupStats_158_64_29 : statsWU 158 64 29 = (137160, 12931470, 5609615, 1415992050) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_158_64_29
theorem groupStats_159_64_29 : statsWU 159 64 29 = (138240, 13103190, 5655340, 1443295530) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_159_64_29
theorem groupStats_160_64_29 : statsWU 160 64 29 = (139320, 13275990, 5701065, 1470943530) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_160_64_29
theorem groupStats_161_64_29 : statsWU 161 64 29 = (140400, 13449870, 5746790, 1498938210) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_161_64_29
theorem groupStats_162_64_29 : statsWU 162 64 29 = (141480, 13624830, 5792515, 1527281730) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_162_64_29
theorem groupStats_173_64_29 : statsWU 173 64 29 = (153360, 15620670, 6295490, 1862701650) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_173_64_29
theorem groupStats_227_64_29 : statsWU 227 64 29 = (211680, 27313830, 8764640, 4221347130) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_227_64_29
theorem groupStats_229_64_29 : statsWU 229 64 29 = (213840, 27807390, 8856090, 4334126130) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_229_64_29
theorem groupStats_265_64_29 : statsWU 265 64 29 = (252720, 37430190, 10502190, 6719964930) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_64_29
theorem groupStats_266_64_29 : statsWU 266 64 29 = (253800, 37717470, 10547915, 6796381410) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_64_29

def baseRank_64_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData366
def tailRank_64_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData74
theorem rank_eq_64_30 : buildWUTables 64 30 = (baseRank_64_30, tailRank_64_30) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_64_30
private theorem baseStats_64_30 : tailBase 64 30 = (34720, 1550465, 1275650, 75076575) := by decide +kernel
private theorem plateStats_64_30 : tailPlate 64 30 = (1085, 46035) := by decide +kernel
theorem groupStats_141_64_30 : statsWU 141 64 30 = (119350, 10225040, 4866380, 1007120870) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_141_64_30
theorem groupStats_142_64_30 : statsWU 142 64 30 = (120435, 10379110, 4912415, 1028998810) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_142_64_30
theorem groupStats_143_64_30 : statsWU 143 64 30 = (121520, 10534265, 4958450, 1051185975) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_64_30
theorem groupStats_144_64_30 : statsWU 144 64 30 = (122605, 10690505, 5004485, 1073684535) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_64_30
theorem groupStats_145_64_30 : statsWU 145 64 30 = (123690, 10847830, 5050520, 1096496660) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_145_64_30
theorem groupStats_146_64_30 : statsWU 146 64 30 = (124775, 11006240, 5096555, 1119624520) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_146_64_30
theorem groupStats_147_64_30 : statsWU 147 64 30 = (125860, 11165735, 5142590, 1143070285) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_147_64_30
theorem groupStats_148_64_30 : statsWU 148 64 30 = (126945, 11326315, 5188625, 1166836125) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_148_64_30
theorem groupStats_157_64_30 : statsWU 157 64 30 = (136710, 12820360, 5602940, 1395490110) :=
  statsWU_of_cached (by decide) baseStats_64_30 plateStats_64_30 (by decide +kernel)
theorem groupStats_158_64_30 : statsWU 158 64 30 = (137795, 12991790, 5648975, 1422576050) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_158_64_30
theorem groupStats_159_64_30 : statsWU 159 64 30 = (138880, 13164305, 5695010, 1450005935) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_159_64_30
theorem groupStats_160_64_30 : statsWU 160 64 30 = (139965, 13337905, 5741045, 1477781935) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_160_64_30
theorem groupStats_161_64_30 : statsWU 161 64 30 = (141050, 13512590, 5787080, 1505906220) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_161_64_30
theorem groupStats_162_64_30 : statsWU 162 64 30 = (142135, 13688360, 5833115, 1534380960) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_162_64_30
theorem groupStats_172_64_30 : statsWU 172 64 30 = (152985, 15505735, 6293465, 1838880785) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_172_64_30
theorem groupStats_173_64_30 : statsWU 173 64 30 = (154070, 15693440, 6339500, 1871353750) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_173_64_30
theorem groupStats_228_64_30 : statsWU 228 64 30 = (213745, 27688115, 8871425, 4297321525) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_228_64_30
theorem groupStats_264_64_30 : statsWU 264 64 30 = (252805, 37316405, 10528685, 6674910235) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_64_30
theorem groupStats_265_64_30 : statsWU 265 64 30 = (253890, 37603930, 10574720, 6751104360) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_64_30

def baseRank_64_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData367
def tailRank_64_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData80
theorem rank_eq_64_31 : buildWUTables 64 31 = (baseRank_64_31, tailRank_64_31) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_64_31
private theorem baseStats_64_31 : tailBase 64 31 = (34816, 1555024, 1281696, 75301296) := by decide +kernel
private theorem plateStats_64_31 : tailPlate 64 31 = (1088, 46224) := by decide +kernel
theorem groupStats_141_64_31 : statsWU 141 64 31 = (119680, 10253584, 4887168, 1009922672) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_141_64_31
theorem groupStats_142_64_31 : statsWU 142 64 31 = (120768, 10408080, 4933392, 1031861104) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_142_64_31
theorem groupStats_143_64_31 : statsWU 143 64 31 = (121856, 10563664, 4979616, 1054109616) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_64_31
theorem groupStats_144_64_31 : statsWU 144 64 31 = (122944, 10720336, 5025840, 1076670384) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_64_31
theorem groupStats_145_64_31 : statsWU 145 64 31 = (124032, 10878096, 5072064, 1099545584) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_145_64_31
theorem groupStats_146_64_31 : statsWU 146 64 31 = (125120, 11036944, 5118288, 1122737392) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_146_64_31
theorem groupStats_147_64_31 : statsWU 147 64 31 = (126208, 11196880, 5164512, 1146247984) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_147_64_31
theorem groupStats_148_64_31 : statsWU 148 64 31 = (127296, 11357904, 5210736, 1170079536) :=
  statsWU_of_cached (by decide) baseStats_64_31 plateStats_64_31 (by decide +kernel)
theorem groupStats_157_64_31 : statsWU 157 64 31 = (137088, 12856080, 5626752, 1399365744) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_157_64_31
theorem groupStats_158_64_31 : statsWU 158 64 31 = (138176, 13027984, 5672976, 1426526576) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_158_64_31
theorem groupStats_159_64_31 : statsWU 159 64 31 = (139264, 13200976, 5719200, 1454032304) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_159_64_31
theorem groupStats_160_64_31 : statsWU 160 64 31 = (140352, 13375056, 5765424, 1481885104) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_160_64_31
theorem groupStats_161_64_31 : statsWU 161 64 31 = (141440, 13550224, 5811648, 1510087152) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_161_64_31
theorem groupStats_162_64_31 : statsWU 162 64 31 = (142528, 13726480, 5857872, 1538640624) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_162_64_31
theorem groupStats_171_64_31 : statsWU 171 64 31 = (152320, 15361744, 6273888, 1811794992) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_171_64_31
theorem groupStats_228_64_31 : statsWU 228 64 31 = (214336, 27764944, 8908656, 4309220656) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_228_64_31
theorem groupStats_263_64_31 : statsWU 263 64 31 = (252416, 37132624, 10526496, 6617554096) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_64_31
theorem groupStats_264_64_31 : statsWU 264 64 31 = (253504, 37419856, 10572720, 6693383344) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_64_31

def baseRank_64_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData368
def tailRank_64_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData88
theorem rank_eq_64_32 : buildWUTables 64 32 = (baseRank_64_32, tailRank_64_32) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_64_32
theorem groupStats_228_64_32 : statsWU 228 64 32 = (214533, 27790554, 8921264, 4313187054) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_228_64_32
theorem groupStats_248_64_32 : statsWU 248 64 32 = (236313, 32985084, 9847024, 5552806644) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_248_64_32
theorem groupStats_263_64_32 : statsWU 263 64 32 = (252648, 37166844, 10541344, 6623642124) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_64_32

def baseRank_64_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData368
def tailRank_64_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData88
theorem rank_eq_64_33 : buildWUTables 64 33 = (baseRank_64_33, tailRank_64_33) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_64_33
theorem groupStats_228_64_33 : statsWU 228 64 33 = (214533, 27790554, 8921264, 4313187054) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_228_64_33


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

def baseRank_65_29 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData370
def tailRank_65_29 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData68
theorem rank_eq_65_29 : buildWUTables 65 29 = (baseRank_65_29, tailRank_65_29) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_65_29
private theorem baseStats_65_29 : tailBase 65 29 = (36075, 1635770, 1339740, 80446880) := by decide +kernel
private theorem plateStats_65_29 : tailPlate 65 29 = (1110, 47675) := by decide +kernel
theorem groupStats_141_65_29 : statsWU 141 65 29 = (121545, 10439180, 5010715, 1029420290) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_141_65_29
theorem groupStats_142_65_29 : statsWU 142 65 29 = (122655, 10596800, 5058390, 1051802330) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_142_65_29
theorem groupStats_143_65_29 : statsWU 143 65 29 = (123765, 10755530, 5106065, 1074500720) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_65_29
theorem groupStats_144_65_29 : statsWU 144 65 29 = (124875, 10915370, 5153740, 1097517680) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_65_29
theorem groupStats_145_65_29 : statsWU 145 65 29 = (125985, 11076320, 5201415, 1120855430) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_145_65_29
theorem groupStats_146_65_29 : statsWU 146 65 29 = (127095, 11238380, 5249090, 1144516190) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_146_65_29
theorem groupStats_147_65_29 : statsWU 147 65 29 = (128205, 11401550, 5296765, 1168502180) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_147_65_29
theorem groupStats_148_65_29 : statsWU 148 65 29 = (129315, 11565830, 5344440, 1192815620) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_148_65_29
theorem groupStats_149_65_29 : statsWU 149 65 29 = (130425, 11731220, 5392115, 1217458730) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_149_65_29
theorem groupStats_154_65_29 : statsWU 154 65 29 = (135975, 12574820, 5630490, 1345697030) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_154_65_29
theorem groupStats_155_65_29 : statsWU 155 65 29 = (137085, 12746870, 5678165, 1372364780) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_155_65_29
theorem groupStats_156_65_29 : statsWU 156 65 29 = (138195, 12920030, 5725840, 1399377740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_156_65_29
theorem groupStats_157_65_29 : statsWU 157 65 29 = (139305, 13094300, 5773515, 1426738130) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_157_65_29
theorem groupStats_158_65_29 : statsWU 158 65 29 = (140415, 13269680, 5821190, 1454448170) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_158_65_29
theorem groupStats_159_65_29 : statsWU 159 65 29 = (141525, 13446170, 5868865, 1482510080) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_159_65_29
theorem groupStats_160_65_29 : statsWU 160 65 29 = (142635, 13623770, 5916540, 1510926080) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_160_65_29
theorem groupStats_161_65_29 : statsWU 161 65 29 = (143745, 13802480, 5964215, 1539698390) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_161_65_29
theorem groupStats_162_65_29 : statsWU 162 65 29 = (144855, 13982300, 6011890, 1568829230) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_162_65_29
theorem groupStats_163_65_29 : statsWU 163 65 29 = (145965, 14163230, 6059565, 1598320820) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_163_65_29
theorem groupStats_168_65_29 : statsWU 168 65 29 = (151515, 15084530, 6297940, 1751267720) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_168_65_29
theorem groupStats_169_65_29 : statsWU 169 65 29 = (152625, 15272120, 6345615, 1782970430) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_169_65_29
theorem groupStats_170_65_29 : statsWU 170 65 29 = (153735, 15460820, 6393290, 1815049430) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_170_65_29
theorem groupStats_174_65_29 : statsWU 174 65 29 = (158175, 16226720, 6583990, 1947172730) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_174_65_29
theorem groupStats_175_65_29 : statsWU 175 65 29 = (159285, 16420970, 6631665, 1981166480) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_175_65_29
theorem groupStats_211_65_29 : statsWU 211 65 29 = (199245, 24153230, 8347965, 3481671140) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_223_65_29 : statsWU 223 65 29 = (212565, 27050330, 8920065, 4111949120) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_223_65_29
theorem groupStats_260_65_29 : statsWU 260 65 29 = (253635, 36989270, 10684040, 6521854580) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_65_29
theorem groupStats_261_65_29 : statsWU 261 65 29 = (254745, 37278980, 10731715, 6597468890) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_65_29
theorem groupStats_262_65_29 : statsWU 262 65 29 = (255855, 37569800, 10779390, 6673663730) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_65_29
theorem groupStats_263_65_29 : statsWU 263 65 29 = (256965, 37861730, 10827065, 6750441320) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_65_29
theorem groupStats_264_65_29 : statsWU 264 65 29 = (258075, 38154770, 10874740, 6827803880) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_65_29
theorem groupStats_265_65_29 : statsWU 265 65 29 = (259185, 38448920, 10922415, 6905753630) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_65_29
theorem groupStats_266_65_29 : statsWU 266 65 29 = (260295, 38744180, 10970090, 6984292790) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_65_29
theorem groupStats_267_65_29 : statsWU 267 65 29 = (261405, 39040550, 11017765, 7063423580) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_65_29

def baseRank_65_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData371
def tailRank_65_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData75
theorem rank_eq_65_30 : buildWUTables 65 30 = (baseRank_65_30, tailRank_65_30) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_65_30
private theorem baseStats_65_30 : tailBase 65 30 = (36270, 1645170, 1351910, 80917440) := by decide +kernel
private theorem plateStats_65_30 : tailPlate 65 30 = (1116, 48050) := by decide +kernel
theorem groupStats_141_65_30 : statsWU 141 65 30 = (122202, 10496166, 5051760, 1035020436) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_141_65_30
theorem groupStats_142_65_30 : statsWU 142 65 30 = (123318, 10654638, 5099810, 1057523460) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_142_65_30
theorem groupStats_143_65_30 : statsWU 143 65 30 = (124434, 10814226, 5147860, 1080344544) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_65_30
theorem groupStats_144_65_30 : statsWU 144 65 30 = (125550, 10974930, 5195910, 1103485920) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_65_30
theorem groupStats_145_65_30 : statsWU 145 65 30 = (126666, 11136750, 5243960, 1126949820) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_145_65_30
theorem groupStats_146_65_30 : statsWU 146 65 30 = (127782, 11299686, 5292010, 1150738476) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_146_65_30
theorem groupStats_147_65_30 : statsWU 147 65 30 = (128898, 11463738, 5340060, 1174854120) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_147_65_30
theorem groupStats_148_65_30 : statsWU 148 65 30 = (130014, 11628906, 5388110, 1199298984) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_148_65_30
theorem groupStats_149_65_30 : statsWU 149 65 30 = (131130, 11795190, 5436160, 1224075300) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_153_65_30 : statsWU 153 65 30 = (135594, 12471486, 5628360, 1326539724) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_153_65_30
theorem groupStats_154_65_30 : statsWU 154 65 30 = (136710, 12643350, 5676410, 1353006780) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_154_65_30
theorem groupStats_155_65_30 : statsWU 155 65 30 = (137826, 12816330, 5724460, 1379818680) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_155_65_30
theorem groupStats_156_65_30 : statsWU 156 65 30 = (138942, 12990426, 5772510, 1406977656) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_156_65_30
theorem groupStats_157_65_30 : statsWU 157 65 30 = (140058, 13165638, 5820560, 1434485940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_157_65_30
theorem groupStats_158_65_30 : statsWU 158 65 30 = (141174, 13341966, 5868610, 1462345764) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_158_65_30
theorem groupStats_159_65_30 : statsWU 159 65 30 = (142290, 13519410, 5916660, 1490559360) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_159_65_30
theorem groupStats_160_65_30 : statsWU 160 65 30 = (143406, 13697970, 5964710, 1519128960) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_160_65_30
theorem groupStats_161_65_30 : statsWU 161 65 30 = (144522, 13877646, 6012760, 1548056796) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_161_65_30
theorem groupStats_162_65_30 : statsWU 162 65 30 = (145638, 14058438, 6060810, 1577345100) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_162_65_30
theorem groupStats_167_65_30 : statsWU 167 65 30 = (151218, 14979138, 6301060, 1729271760) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_167_65_30
theorem groupStats_174_65_30 : statsWU 174 65 30 = (159030, 16314990, 6637410, 1957733700) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_174_65_30
theorem groupStats_175_65_30 : statsWU 175 65 30 = (160146, 16510290, 6685460, 1991911200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_175_65_30
theorem groupStats_176_65_30 : statsWU 176 65 30 = (161262, 16706706, 6733510, 2026480416) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_176_65_30
theorem groupStats_259_65_30 : statsWU 259 65 30 = (253890, 36899610, 10721660, 6481701960) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_65_30
theorem groupStats_260_65_30 : statsWU 260 65 30 = (255006, 37189770, 10769710, 6557143560) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_65_30
theorem groupStats_261_65_30 : statsWU 261 65 30 = (256122, 37481046, 10817760, 6633166596) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_65_30
theorem groupStats_262_65_30 : statsWU 262 65 30 = (257238, 37773438, 10865810, 6709773300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_65_30
theorem groupStats_263_65_30 : statsWU 263 65 30 = (258354, 38066946, 10913860, 6786965904) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_65_30
theorem groupStats_264_65_30 : statsWU 264 65 30 = (259470, 38361570, 10961910, 6864746640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_65_30
theorem groupStats_265_65_30 : statsWU 265 65 30 = (260586, 38657310, 11009960, 6943117740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_65_30
theorem groupStats_266_65_30 : statsWU 266 65 30 = (261702, 38954166, 11058010, 7022081436) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_65_30

def baseRank_65_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData372
def tailRank_65_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData81
theorem rank_eq_65_31 : buildWUTables 65 31 = (baseRank_65_31, tailRank_65_31) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_65_31
private theorem baseStats_65_31 : tailBase 65 31 = (36400, 1651440, 1360160, 81231360) := by decide +kernel
private theorem plateStats_65_31 : tailPlate 65 31 = (1120, 48304) := by decide +kernel
theorem groupStats_141_65_31 : statsWU 141 65 31 = (122640, 10534160, 5079568, 1038754080) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_141_65_31
theorem groupStats_142_65_31 : statsWU 142 65 31 = (123760, 10693200, 5127872, 1061337760) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_142_65_31
theorem groupStats_143_65_31 : statsWU 143 65 31 = (124880, 10853360, 5176176, 1084240640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_65_31
theorem groupStats_144_65_31 : statsWU 144 65 31 = (126000, 11014640, 5224480, 1107464960) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_65_31
theorem groupStats_145_65_31 : statsWU 145 65 31 = (127120, 11177040, 5272784, 1131012960) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_145_65_31
theorem groupStats_146_65_31 : statsWU 146 65 31 = (128240, 11340560, 5321088, 1154886880) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_146_65_31
theorem groupStats_147_65_31 : statsWU 147 65 31 = (129360, 11505200, 5369392, 1179088960) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_147_65_31
theorem groupStats_148_65_31 : statsWU 148 65 31 = (130480, 11670960, 5417696, 1203621440) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_148_65_31
theorem groupStats_149_65_31 : statsWU 149 65 31 = (131600, 11837840, 5466000, 1228486560) :=
  statsWU_of_cached (by decide) baseStats_65_31 plateStats_65_31 (by decide +kernel)
theorem groupStats_152_65_31 : statsWU 152 65 31 = (134960, 12345200, 5610912, 1305100160) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_152_65_31
theorem groupStats_153_65_31 : statsWU 153 65 31 = (136080, 12516560, 5659216, 1331318240) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_153_65_31
theorem groupStats_154_65_31 : statsWU 154 65 31 = (137200, 12689040, 5707520, 1357880160) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_154_65_31
theorem groupStats_155_65_31 : statsWU 155 65 31 = (138320, 12862640, 5755824, 1384788160) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_155_65_31
theorem groupStats_156_65_31 : statsWU 156 65 31 = (139440, 13037360, 5804128, 1412044480) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_156_65_31
theorem groupStats_157_65_31 : statsWU 157 65 31 = (140560, 13213200, 5852432, 1439651360) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_157_65_31
theorem groupStats_158_65_31 : statsWU 158 65 31 = (141680, 13390160, 5900736, 1467611040) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_158_65_31
theorem groupStats_159_65_31 : statsWU 159 65 31 = (142800, 13568240, 5949040, 1495925760) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_159_65_31
theorem groupStats_160_65_31 : statsWU 160 65 31 = (143920, 13747440, 5997344, 1524597760) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_160_65_31
theorem groupStats_161_65_31 : statsWU 161 65 31 = (145040, 13927760, 6045648, 1553629280) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_161_65_31
theorem groupStats_162_65_31 : statsWU 162 65 31 = (146160, 14109200, 6093952, 1583022560) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_162_65_31
theorem groupStats_174_65_31 : statsWU 174 65 31 = (159600, 16373840, 6673600, 1964774560) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_174_65_31
theorem groupStats_175_65_31 : statsWU 175 65 31 = (160720, 16569840, 6721904, 1999074560) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_175_65_31
theorem groupStats_176_65_31 : statsWU 176 65 31 = (161840, 16766960, 6770208, 2033767680) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_176_65_31
theorem groupStats_179_65_31 : statsWU 179 65 31 = (165200, 17365040, 6915120, 2140228160) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_179_65_31
theorem groupStats_258_65_31 : statsWU 258 65 31 = (253680, 36742160, 10731136, 6429827040) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_65_31
theorem groupStats_259_65_31 : statsWU 259 65 31 = (254800, 37032240, 10779440, 6504957760) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_65_31
theorem groupStats_260_65_31 : statsWU 260 65 31 = (255920, 37323440, 10827744, 6580669760) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_65_31
theorem groupStats_261_65_31 : statsWU 261 65 31 = (257040, 37615760, 10876048, 6656965280) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_65_31
theorem groupStats_262_65_31 : statsWU 262 65 31 = (258160, 37909200, 10924352, 6733846560) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_65_31
theorem groupStats_263_65_31 : statsWU 263 65 31 = (259280, 38203760, 10972656, 6811315840) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_65_31
theorem groupStats_264_65_31 : statsWU 264 65 31 = (260400, 38499440, 11020960, 6889375360) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_65_31
theorem groupStats_265_65_31 : statsWU 265 65 31 = (261520, 38796240, 11069264, 6968027360) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_65_31

def baseRank_65_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData373
def tailRank_65_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData89
theorem rank_eq_65_32 : buildWUTables 65 32 = (baseRank_65_32, tailRank_65_32) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_65_32
theorem groupStats_258_65_32 : statsWU 258 65 32 = (254133, 36807958, 10760354, 6441320842) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_65_32
theorem groupStats_259_65_32 : statsWU 259 65 32 = (255255, 37098556, 10808787, 6516585724) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_65_32
theorem groupStats_260_65_32 : statsWU 260 65 32 = (256377, 37390276, 10857220, 6592432924) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_65_32
theorem groupStats_261_65_32 : statsWU 261 65 32 = (257499, 37683118, 10905653, 6668864686) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_65_32
theorem groupStats_262_65_32 : statsWU 262 65 32 = (258621, 37977082, 10954086, 6745883254) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_65_32
theorem groupStats_263_65_32 : statsWU 263 65 32 = (259743, 38272168, 11002519, 6823490872) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_65_32
theorem groupStats_264_65_32 : statsWU 264 65 32 = (260865, 38568376, 11050952, 6901689784) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_65_32

def baseRank_65_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData373
def tailRank_65_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData89
theorem rank_eq_65_33 : buildWUTables 65 33 = (baseRank_65_33, tailRank_65_33) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_65_33
theorem groupStats_258_65_33 : statsWU 258 65 33 = (254133, 36807958, 10760354, 6441320842) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_65_33
theorem groupStats_259_65_33 : statsWU 259 65 33 = (255255, 37098556, 10808787, 6516585724) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_65_33
theorem groupStats_260_65_33 : statsWU 260 65 33 = (256377, 37390276, 10857220, 6592432924) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_65_33
theorem groupStats_261_65_33 : statsWU 261 65 33 = (257499, 37683118, 10905653, 6668864686) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_65_33
theorem groupStats_262_65_33 : statsWU 262 65 33 = (258621, 37977082, 10954086, 6745883254) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_65_33
theorem groupStats_263_65_33 : statsWU 263 65 33 = (259743, 38272168, 11002519, 6823490872) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_65_33


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece23
