import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle008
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

namespace Koala7000.Anchor25QCert.W11Route7040

open BTree renaming node → n, leaf → l
private abbrev q0 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

private theorem baseStats_52_24 : tailBase 52 24 = (18850, 681500, 560250, 26745250) := by decide +kernel
private theorem plateStats_52_24 : tailPlate 52 24 = (725, 24950) := by decide +kernel
theorem groupStats_185_52_24 : statsWU 185 52 24 = (116000, 12193775, 3903550, 1536310525) :=
  statsWU_of_cached (by decide) baseStats_52_24 plateStats_52_24 (by decide +kernel)


end Koala7000.Anchor25QCert.W11Route7040

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Route7040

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


end Koala7000.Anchor25QCert.W11Route7040

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Route7040

open BTree renaming node → n, leaf → l
private abbrev q2 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_83_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData131
def tailRank_83_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData24
theorem rank_eq_83_38 : buildWUTables 83 38 = (baseRank_83_38, tailRank_83_38) := by decide +kernel
private theorem baseStats_83_38 : tailBase 83 38 = (74451, 4325633, 3550833, 272284649) := by decide +kernel
private theorem plateStats_83_38 : tailPlate 83 38 = (1794, 98657) := by decide +kernel
theorem groupStats_223_83_38 : statsWU 223 83 38 = (327405, 43027595, 17461470, 6612745295) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)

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


end Koala7000.Anchor25QCert.W11Route7040

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Route7040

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

def baseRank_125_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData206
def tailRank_125_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData104
theorem rank_eq_125_61 : buildWUTables 125 61 = (baseRank_125_61, tailRank_125_61) := by decide +kernel
private theorem baseStats_125_61 : tailBase 125 61 = (251875, 22132760, 18233270, 2104195990) := by decide +kernel
private theorem plateStats_125_61 : tailPlate 125 61 = (4030, 335079) := by decide +kernel
theorem groupStats_373_125_61 : statsWU 373 125 61 = (1255345, 271996790, 101667941, 69504934460) :=
  statsWU_of_cached (by decide) baseStats_125_61 plateStats_125_61 (by decide +kernel)
theorem groupStats_374_125_61 : statsWU 374 125 61 = (1259375, 273504010, 102003020, 70068634740) :=
  statsWU_of_cached (by decide) baseStats_125_61 plateStats_125_61 (by decide +kernel)


end Koala7000.Anchor25QCert.W11Route7040

end BundlePiece3

section BundlePiece4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Route7040

open BTree renaming node → n, leaf → l
private abbrev q4 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_128_62 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData209
def tailRank_128_62 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData107
theorem rank_eq_128_62 : buildWUTables 128 62 = (baseRank_128_62, tailRank_128_62) := by decide +kernel
private theorem baseStats_128_62 : tailBase 128 62 = (270144, 24311553, 20022786, 2367093183) := by decide +kernel
private theorem plateStats_128_62 : tailPlate 128 62 = (4221, 359331) := by decide +kernel
theorem groupStats_384_128_62 : statsWU 384 128 62 = (1354941, 302019585, 112370853, 79431072063) :=
  statsWU_of_cached (by decide) baseStats_128_62 plateStats_128_62 (by decide +kernel)


end Koala7000.Anchor25QCert.W11Route7040

end BundlePiece4
