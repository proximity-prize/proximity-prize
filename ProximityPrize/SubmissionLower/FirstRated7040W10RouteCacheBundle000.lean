import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle011
import ProximityPrize.SubmissionLower.AnchorStatsTail7034
import ProximityPrize.SubmissionLower.PackedRankData7040Part002
import ProximityPrize.SubmissionLower.PackedRankData7040Part000
import ProximityPrize.SubmissionLower.PackedRankData7040Part003
import ProximityPrize.SubmissionLower.PackedRankData7040Part001
import ProximityPrize.SubmissionLower.PackedRankData7040Part004

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W10Route7040

open BTree renaming node → n, leaf → l
private abbrev q0 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

private theorem baseStats_52_24 : tailBase 52 24 = (18850, 681500, 560250, 26745250) := by decide +kernel
private theorem plateStats_52_24 : tailPlate 52 24 = (725, 24950) := by decide +kernel
theorem groupStats_184_52_24 : statsWU 184 52 24 = (115275, 12059650, 3878600, 1511497400) :=
  statsWU_of_cached (by decide) baseStats_52_24 plateStats_52_24 (by decide +kernel)
theorem groupStats_185_52_24 : statsWU 185 52 24 = (116000, 12193775, 3903550, 1536310525) :=
  statsWU_of_cached (by decide) baseStats_52_24 plateStats_52_24 (by decide +kernel)

private theorem baseStats_57_26 : tailBase 57 26 = (24624, 977328, 802458, 42090048) := by decide +kernel
private theorem plateStats_57_26 : tailPlate 57 26 = (864, 32580) := by decide +kernel
theorem groupStats_182_57_26 : statsWU 182 57 26 = (133488, 13986576, 4907538, 1740713184) :=
  statsWU_of_cached (by decide) baseStats_57_26 plateStats_57_26 (by decide +kernel)


end Koala7000.Anchor25QCert.W10Route7040

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W10Route7040

open BTree renaming node → n, leaf → l
private abbrev q1 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_81_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData128
def tailRank_81_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData21
theorem rank_eq_81_37 : buildWUTables 81 37 = (baseRank_81_37, tailRank_81_37) := by decide +kernel
private theorem baseStats_81_37 : tailBase 81 37 = (69255, 3925590, 3221868, 241098600) := by decide +kernel
private theorem plateStats_81_37 : tailPlate 81 37 = (1710, 91751) := by decide +kernel
theorem groupStats_213_81_37 : statsWU 213 81 37 = (296685, 37357800, 15424751, 5490865290) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_214_81_37 : statsWU 214 81 37 = (298395, 37723740, 15516502, 5569176450) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)

def baseRank_83_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData131
def tailRank_83_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData24
theorem rank_eq_83_38 : buildWUTables 83 38 = (baseRank_83_38, tailRank_83_38) := by decide +kernel
private theorem baseStats_83_38 : tailBase 83 38 = (74451, 4325633, 3550833, 272284649) := by decide +kernel
private theorem plateStats_83_38 : tailPlate 83 38 = (1794, 98657) := by decide +kernel
theorem groupStats_223_83_38 : statsWU 223 83 38 = (327405, 43027595, 17461470, 6612745295) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)


end Koala7000.Anchor25QCert.W10Route7040

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W10Route7040

open BTree renaming node → n, leaf → l
private abbrev q2 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

private theorem baseStats_96_46 : tailBase 96 46 = (115056, 7746305, 6378370, 564657295) := by decide +kernel
private theorem plateStats_96_46 : tailPlate 96 46 = (2397, 152891) := by decide +kernel
theorem groupStats_354_96_46 : statsWU 354 96 46 = (735879, 147431480, 45977139, 35464222240) :=
  statsWU_of_cached (by decide) baseStats_96_46 plateStats_96_46 (by decide +kernel)

def baseRank_99_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData144
def tailRank_99_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData39
theorem rank_eq_99_47 : buildWUTables 99 47 = (baseRank_99_47, tailRank_99_47) := by decide +kernel
private theorem baseStats_99_47 : tailBase 99 47 = (125928, 8745424, 7197224, 657539624) := by decide +kernel
private theorem plateStats_99_47 : tailPlate 99 47 = (2544, 167288) := by decide +kernel
theorem groupStats_360_99_47 : statsWU 360 99 47 = (792456, 161713600, 51026680, 39576442808) :=
  statsWU_of_cached (by decide) baseStats_99_47 plateStats_99_47 (by decide +kernel)

def baseRank_101_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData149
def tailRank_101_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData46
theorem rank_eq_101_49 : buildWUTables 101 49 = (baseRank_101_49, tailRank_101_49) := by decide +kernel
private theorem baseStats_101_49 : tailBase 101 49 = (133825, 9484350, 7813250, 727623750) := by decide +kernel
private theorem plateStats_101_49 : tailPlate 101 49 = (2650, 177925) := by decide +kernel
theorem groupStats_372_101_49 : statsWU 372 101 49 = (854625, 179953550, 56208850, 45487501750) :=
  statsWU_of_cached (by decide) baseStats_101_49 plateStats_101_49 (by decide +kernel)


end Koala7000.Anchor25QCert.W10Route7040

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W10Route7040

open BTree renaming node → n, leaf → l
private abbrev q3 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_104_50 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData154
def tailRank_104_50 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData50
theorem rank_eq_104_50 : buildWUTables 104 50 = (baseRank_104_50, tailRank_104_50) := by decide +kernel
private theorem baseStats_104_50 : tailBase 104 50 = (145860, 10646845, 8767410, 841224175) := by decide +kernel
private theorem plateStats_104_50 : tailPlate 104 50 = (2805, 193885) := by decide +kernel
theorem groupStats_377_104_50 : statsWU 377 104 50 = (914430, 195487930, 61891900, 50103871180) :=
  statsWU_of_cached (by decide) baseStats_104_50 plateStats_104_50 (by decide +kernel)

def baseRank_114_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData174
def tailRank_114_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData77
theorem rank_eq_114_57 : buildWUTables 114 57 = (baseRank_114_57, tailRank_114_57) := by decide +kernel
private theorem baseStats_114_57 : tailBase 114 57 = (191748, 15355819, 12655919, 1330747099) := by decide +kernel
private theorem plateStats_114_57 : tailPlate 114 57 = (3364, 255113) := by decide +kernel
theorem groupStats_377_114_57 : statsWU 377 114 57 = (1079844, 233383387, 80005751, 60014502603) :=
  statsWU_of_cached (by decide) baseStats_114_57 plateStats_114_57 (by decide +kernel)

def baseRank_117_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData182
def tailRank_117_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData84
theorem rank_eq_117_58 : buildWUTables 117 58 = (baseRank_117_58, tailRank_117_58) := by decide +kernel
private theorem baseStats_117_58 : tailBase 117 58 = (207090, 17024450, 14030200, 1514406100) := by decide +kernel
private theorem plateStats_117_58 : tailPlate 117 58 = (3540, 275530) := by decide +kernel
theorem groupStats_384_117_58 : statsWU 384 117 58 = (1155810, 254678810, 87872240, 66725149660) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)


end Koala7000.Anchor25QCert.W10Route7040

end BundlePiece3

section BundlePiece4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W10Route7040

open BTree renaming node → n, leaf → l
private abbrev q4 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_118_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData186
def tailRank_118_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData89
theorem rank_eq_118_59 : buildWUTables 118 59 = (baseRank_118_59, tailRank_118_59) := by decide +kernel
private theorem baseStats_118_59 : tailBase 118 59 = (212400, 17611500, 14514590, 1580096700) := by decide +kernel
private theorem plateStats_118_59 : tailPlate 118 59 = (3600, 282610) := by decide +kernel
theorem groupStats_366_118_59 : statsWU 366 118 59 = (1108800, 234540300, 84884480, 58708266300) :=
  statsWU_of_cached (by decide) baseStats_118_59 plateStats_118_59 (by decide +kernel)

def baseRank_121_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData195
def tailRank_121_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData96
theorem rank_eq_121_60 : buildWUTables 121 60 = (baseRank_121_60, tailRank_121_60) := by decide +kernel
private theorem baseStats_121_60 : tailBase 121 60 = (228811, 19458390, 16035680, 1790436620) := by decide +kernel
private theorem plateStats_121_60 : tailPlate 121 60 = (3782, 304451) := by decide +kernel
theorem groupStats_375_121_60 : statsWU 375 121 60 = (1193221, 258632070, 93670685, 66331325580) :=
  statsWU_of_cached (by decide) baseStats_121_60 plateStats_121_60 (by decide +kernel)

def baseRank_126_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData207
def tailRank_126_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData105
theorem rank_eq_126_61 : buildWUTables 126 61 = (baseRank_126_61, tailRank_126_61) := by decide +kernel
private theorem baseStats_126_61 : tailBase 126 61 = (257796, 22835065, 18806615, 2188410125) := by decide +kernel
private theorem plateStats_126_61 : tailPlate 126 61 = (4092, 342891) := by decide +kernel
theorem groupStats_364_126_61 : statsWU 364 126 61 = (1235784, 262442125, 100757564, 65547362705) :=
  statsWU_of_cached (by decide) baseStats_126_61 plateStats_126_61 (by decide +kernel)
theorem groupStats_374_126_61 : statsWU 374 126 61 = (1276704, 277562065, 104186474, 71134518125) :=
  statsWU_of_cached (by decide) baseStats_126_61 plateStats_126_61 (by decide +kernel)


end Koala7000.Anchor25QCert.W10Route7040

end BundlePiece4

section BundlePiece5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W10Route7040

open BTree renaming node → n, leaf → l
private abbrev q5 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_129_62 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData210
def tailRank_129_62 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData108
theorem rank_eq_129_62 : buildWUTables 129 62 = (baseRank_129_62, tailRank_129_62) := by decide +kernel
private theorem baseStats_129_62 : tailBase 129 62 = (276318, 25062114, 20634054, 2459313024) := by decide +kernel
private theorem plateStats_129_62 : tailPlate 129 62 = (4284, 367458) := by decide +kernel
theorem groupStats_375_129_62 : statsWU 375 129 62 = (1334466, 291715410, 111396180, 75035568048) :=
  statsWU_of_cached (by decide) baseStats_129_62 plateStats_129_62 (by decide +kernel)
theorem groupStats_384_129_62 : statsWU 384 129 62 = (1373022, 306366690, 114703302, 80603311488) :=
  statsWU_of_cached (by decide) baseStats_129_62 plateStats_129_62 (by decide +kernel)


end Koala7000.Anchor25QCert.W10Route7040

end BundlePiece5
