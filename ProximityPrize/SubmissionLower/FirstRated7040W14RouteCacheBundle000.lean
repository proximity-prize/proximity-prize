import ProximityPrize.SubmissionLower.FirstRated7040W11RouteCacheBundle000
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

namespace Koala7000.Anchor25QCert.W14Route7040

open BTree renaming node → n, leaf → l
private abbrev q0 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

private theorem baseStats_52_24 : tailBase 52 24 = (18850, 681500, 560250, 26745250) := by decide +kernel
private theorem plateStats_52_24 : tailPlate 52 24 = (725, 24950) := by decide +kernel
theorem groupStats_185_52_24 : statsWU 185 52 24 = (116000, 12193775, 3903550, 1536310525) :=
  statsWU_of_cached (by decide) baseStats_52_24 plateStats_52_24 (by decide +kernel)


end Koala7000.Anchor25QCert.W14Route7040

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W14Route7040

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


end Koala7000.Anchor25QCert.W14Route7040

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W14Route7040

open BTree renaming node → n, leaf → l
private abbrev q2 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_83_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData131
def tailRank_83_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData24
theorem rank_eq_83_38 : buildWUTables 83 38 = (baseRank_83_38, tailRank_83_38) := by decide +kernel
private theorem baseStats_83_38 : tailBase 83 38 = (74451, 4325633, 3550833, 272284649) := by decide +kernel
private theorem plateStats_83_38 : tailPlate 83 38 = (1794, 98657) := by decide +kernel
theorem groupStats_223_83_38 : statsWU 223 83 38 = (327405, 43027595, 17461470, 6612745295) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)

private theorem baseStats_97_46 : tailBase 97 46 = (118534, 8063978, 6636118, 593970208) := by decide +kernel
private theorem plateStats_97_46 : tailPlate 97 46 = (2444, 157450) := by decide +kernel
theorem groupStats_354_97_46 : statsWU 354 97 46 = (749086, 150253454, 47258218, 36155316444) :=
  statsWU_of_cached (by decide) baseStats_97_46 plateStats_97_46 (by decide +kernel)

private theorem baseStats_100_47 : tailBase 100 47 = (129600, 9091656, 7477312, 690510744) := by decide +kernel
private theorem plateStats_100_47 : tailPlate 100 47 = (2592, 172088) := by decide +kernel
theorem groupStats_360_100_47 : statsWU 360 100 47 = (806112, 164689416, 52392280, 40318328664) :=
  statsWU_of_cached (by decide) baseStats_100_47 plateStats_100_47 (by decide +kernel)


end Koala7000.Anchor25QCert.W14Route7040

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W14Route7040

open BTree renaming node → n, leaf → l
private abbrev q3 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_101_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData149
def tailRank_101_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData46
theorem rank_eq_101_49 : buildWUTables 101 49 = (baseRank_101_49, tailRank_101_49) := by decide +kernel
private theorem baseStats_101_49 : tailBase 101 49 = (133825, 9484350, 7813250, 727623750) := by decide +kernel
private theorem plateStats_101_49 : tailPlate 101 49 = (2650, 177925) := by decide +kernel
theorem groupStats_372_101_49 : statsWU 372 101 49 = (854625, 179953550, 56208850, 45487501750) :=
  statsWU_of_cached (by decide) baseStats_101_49 plateStats_101_49 (by decide +kernel)

def baseRank_104_50 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData154
def tailRank_104_50 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData50
theorem rank_eq_104_50 : buildWUTables 104 50 = (baseRank_104_50, tailRank_104_50) := by decide +kernel
private theorem baseStats_104_50 : tailBase 104 50 = (145860, 10646845, 8767410, 841224175) := by decide +kernel
private theorem plateStats_104_50 : tailPlate 104 50 = (2805, 193885) := by decide +kernel
theorem groupStats_377_104_50 : statsWU 377 104 50 = (914430, 195487930, 61891900, 50103871180) :=
  statsWU_of_cached (by decide) baseStats_104_50 plateStats_104_50 (by decide +kernel)

def baseRank_126_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData207
def tailRank_126_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData105
theorem rank_eq_126_61 : buildWUTables 126 61 = (baseRank_126_61, tailRank_126_61) := by decide +kernel
private theorem baseStats_126_61 : tailBase 126 61 = (257796, 22835065, 18806615, 2188410125) := by decide +kernel
private theorem plateStats_126_61 : tailPlate 126 61 = (4092, 342891) := by decide +kernel
theorem groupStats_374_126_61 : statsWU 374 126 61 = (1276704, 277562065, 104186474, 71134518125) :=
  statsWU_of_cached (by decide) baseStats_126_61 plateStats_126_61 (by decide +kernel)


end Koala7000.Anchor25QCert.W14Route7040

end BundlePiece3

section BundlePiece4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W14Route7040

open BTree renaming node → n, leaf → l
private abbrev q4 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_129_62 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData210
def tailRank_129_62 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData108
theorem rank_eq_129_62 : buildWUTables 129 62 = (baseRank_129_62, tailRank_129_62) := by decide +kernel
private theorem baseStats_129_62 : tailBase 129 62 = (276318, 25062114, 20634054, 2459313024) := by decide +kernel
private theorem plateStats_129_62 : tailPlate 129 62 = (4284, 367458) := by decide +kernel
theorem groupStats_384_129_62 : statsWU 384 129 62 = (1373022, 306366690, 114703302, 80603311488) :=
  statsWU_of_cached (by decide) baseStats_129_62 plateStats_129_62 (by decide +kernel)


end Koala7000.Anchor25QCert.W14Route7040

end BundlePiece4
