import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle009
import ProximityPrize.SubmissionLower.AnchorStatsTail7034
import ProximityPrize.SubmissionLower.PackedRankData7040Part003
import ProximityPrize.SubmissionLower.PackedRankData7040Part001

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularHigh7040

open BTree renaming node → n, leaf → l
private abbrev q0 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_114_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData174
def tailRank_114_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData77
theorem rank_eq_114_58 : buildWUTables 114 58 = (baseRank_114_58, tailRank_114_58) := by decide +kernel
private theorem baseStats_114_58 : tailBase 114 58 = (191748, 15355819, 12655919, 1330747099) := by decide +kernel
private theorem plateStats_114_58 : tailPlate 114 58 = (3364, 255113) := by decide +kernel
theorem groupStats_317_114_58 : statsWU 317 114 58 = (878004, 163243987, 64698971, 35580525923) :=
  statsWU_of_cached (by decide) baseStats_114_58 plateStats_114_58 (by decide +kernel)
theorem groupStats_318_114_58 : statsWU 318 114 58 = (881368, 164313739, 64954084, 35920707059) :=
  statsWU_of_cached (by decide) baseStats_114_58 plateStats_114_58 (by decide +kernel)
theorem groupStats_319_114_58 : statsWU 319 114 58 = (884732, 165386855, 65209197, 36263031063) :=
  statsWU_of_cached (by decide) baseStats_114_58 plateStats_114_58 (by decide +kernel)
theorem groupStats_334_114_58 : statsWU 334 114 58 = (935192, 181887275, 69035892, 41659610323) :=
  statsWU_of_cached (by decide) baseStats_114_58 plateStats_114_58 (by decide +kernel)
theorem groupStats_335_114_58 : statsWU 335 114 58 = (938556, 183014215, 69291005, 42037135223) :=
  statsWU_of_cached (by decide) baseStats_114_58 plateStats_114_58 (by decide +kernel)
theorem groupStats_336_114_58 : statsWU 336 114 58 = (941920, 184144519, 69546118, 42416917367) :=
  statsWU_of_cached (by decide) baseStats_114_58 plateStats_114_58 (by decide +kernel)
theorem groupStats_350_114_58 : statsWU 350 114 58 = (989016, 200321995, 73117700, 47974645683) :=
  statsWU_of_cached (by decide) baseStats_114_58 plateStats_114_58 (by decide +kernel)

def baseRank_115_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData175
def tailRank_115_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData73
theorem rank_eq_115_56 : buildWUTables 115 56 = (baseRank_115_56, tailRank_115_56) := by decide +kernel
private theorem baseStats_115_56 : tailBase 115 56 = (196650, 15887040, 13087960, 1388915010) := by decide +kernel
private theorem plateStats_115_56 : tailPlate 115 56 = (3420, 261554) := by decide +kernel
theorem groupStats_316_115_56 : statsWU 316 115 56 = (887490, 164763060, 65921868, 35820726030) :=
  statsWU_of_cached (by decide) baseStats_115_56 plateStats_115_56 (by decide +kernel)
theorem groupStats_331_115_56 : statsWU 331 115 56 = (938790, 181384260, 69845178, 41206952430) :=
  statsWU_of_cached (by decide) baseStats_115_56 plateStats_115_56 (by decide +kernel)
theorem groupStats_332_115_56 : statsWU 332 115 56 = (942210, 182519700, 70106732, 41583918510) :=
  statsWU_of_cached (by decide) baseStats_115_56 plateStats_115_56 (by decide +kernel)
theorem groupStats_333_115_56 : statsWU 333 115 56 = (945630, 183658560, 70368286, 41963158890) :=
  statsWU_of_cached (by decide) baseStats_115_56 plateStats_115_56 (by decide +kernel)
theorem groupStats_335_115_56 : statsWU 335 115 56 = (952470, 185946540, 70891394, 42728489910) :=
  statsWU_of_cached (by decide) baseStats_115_56 plateStats_115_56 (by decide +kernel)
theorem groupStats_340_115_56 : statsWU 340 115 56 = (969570, 191726340, 72199164, 44682096510) :=
  statsWU_of_cached (by decide) baseStats_115_56 plateStats_115_56 (by decide +kernel)
theorem groupStats_341_115_56 : statsWU 341 115 56 = (972990, 192892560, 72460718, 45079777530) :=
  statsWU_of_cached (by decide) baseStats_115_56 plateStats_115_56 (by decide +kernel)
theorem groupStats_346_115_56 : statsWU 346 115 56 = (990090, 198774960, 73768488, 47103357330) :=
  statsWU_of_cached (by decide) baseStats_115_56 plateStats_115_56 (by decide +kernel)
theorem groupStats_347_115_56 : statsWU 347 115 56 = (993510, 199961700, 74030042, 47515156110) :=
  statsWU_of_cached (by decide) baseStats_115_56 plateStats_115_56 (by decide +kernel)
theorem groupStats_357_115_56 : statsWU 357 115 56 = (1027710, 212017200, 76645582, 51765002010) :=
  statsWU_of_cached (by decide) baseStats_115_56 plateStats_115_56 (by decide +kernel)
theorem groupStats_358_115_56 : statsWU 358 115 56 = (1031130, 213241560, 76907136, 52203322890) :=
  statsWU_of_cached (by decide) baseStats_115_56 plateStats_115_56 (by decide +kernel)
theorem groupStats_359_115_56 : statsWU 359 115 56 = (1034550, 214469340, 77168690, 52644095910) :=
  statsWU_of_cached (by decide) baseStats_115_56 plateStats_115_56 (by decide +kernel)
theorem groupStats_360_115_56 : statsWU 360 115 56 = (1037970, 215700540, 77430244, 53087327910) :=
  statsWU_of_cached (by decide) baseStats_115_56 plateStats_115_56 (by decide +kernel)
theorem groupStats_361_115_56 : statsWU 361 115 56 = (1041390, 216935160, 77691798, 53533025730) :=
  statsWU_of_cached (by decide) baseStats_115_56 plateStats_115_56 (by decide +kernel)
theorem groupStats_362_115_56 : statsWU 362 115 56 = (1044810, 218173200, 77953352, 53981196210) :=
  statsWU_of_cached (by decide) baseStats_115_56 plateStats_115_56 (by decide +kernel)
theorem groupStats_363_115_56 : statsWU 363 115 56 = (1048230, 219414660, 78214906, 54431846190) :=
  statsWU_of_cached (by decide) baseStats_115_56 plateStats_115_56 (by decide +kernel)
theorem groupStats_364_115_56 : statsWU 364 115 56 = (1051650, 220659540, 78476460, 54884982510) :=
  statsWU_of_cached (by decide) baseStats_115_56 plateStats_115_56 (by decide +kernel)
theorem groupStats_365_115_56 : statsWU 365 115 56 = (1055070, 221907840, 78738014, 55340612010) :=
  statsWU_of_cached (by decide) baseStats_115_56 plateStats_115_56 (by decide +kernel)

def baseRank_115_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData176
def tailRank_115_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData78
theorem rank_eq_115_57 : buildWUTables 115 57 = (baseRank_115_57, tailRank_115_57) := by decide +kernel
private theorem baseStats_115_57 : tailBase 115 57 = (196765, 15896901, 13101127, 1389792259) := by decide +kernel
private theorem plateStats_115_57 : tailPlate 115 57 = (3422, 261783) := by decide +kernel
theorem groupStats_331_115_57 : statsWU 331 115 57 = (939339, 181490903, 69908038, 41231115081) :=
  statsWU_of_cached (by decide) baseStats_115_57 plateStats_115_57 (by decide +kernel)
theorem groupStats_332_115_57 : statsWU 332 115 57 = (942761, 182627007, 70169821, 41608301609) :=
  statsWU_of_cached (by decide) baseStats_115_57 plateStats_115_57 (by decide +kernel)
theorem groupStats_333_115_57 : statsWU 333 115 57 = (946183, 183766533, 70431604, 41987763767) :=
  statsWU_of_cached (by decide) baseStats_115_57 plateStats_115_57 (by decide +kernel)
theorem groupStats_340_115_57 : statsWU 340 115 57 = (970137, 191839031, 72264085, 44708291409) :=
  statsWU_of_cached (by decide) baseStats_115_57 plateStats_115_57 (by decide +kernel)
theorem groupStats_341_115_57 : statsWU 341 115 57 = (973559, 193005933, 72525868, 45106204991) :=
  statsWU_of_cached (by decide) baseStats_115_57 plateStats_115_57 (by decide +kernel)
theorem groupStats_345_115_57 : statsWU 345 115 57 = (987247, 197707761, 73573000, 46721300019) :=
  statsWU_of_cached (by decide) baseStats_115_57 plateStats_115_57 (by decide +kernel)
theorem groupStats_346_115_57 : statsWU 346 115 57 = (990669, 198891773, 73834783, 47130968171) :=
  statsWU_of_cached (by decide) baseStats_115_57 plateStats_115_57 (by decide +kernel)
theorem groupStats_357_115_57 : statsWU 357 115 57 = (1028311, 212141757, 76714396, 51795338959) :=
  statsWU_of_cached (by decide) baseStats_115_57 plateStats_115_57 (by decide +kernel)
theorem groupStats_358_115_57 : statsWU 358 115 57 = (1031733, 213366833, 76976179, 52233916167) :=
  statsWU_of_cached (by decide) baseStats_115_57 plateStats_115_57 (by decide +kernel)
theorem groupStats_359_115_57 : statsWU 359 115 57 = (1035155, 214595331, 77237962, 52674946949) :=
  statsWU_of_cached (by decide) baseStats_115_57 plateStats_115_57 (by decide +kernel)
theorem groupStats_360_115_57 : statsWU 360 115 57 = (1038577, 215827251, 77499745, 53118438149) :=
  statsWU_of_cached (by decide) baseStats_115_57 plateStats_115_57 (by decide +kernel)
theorem groupStats_361_115_57 : statsWU 361 115 57 = (1041999, 217062593, 77761528, 53564396611) :=
  statsWU_of_cached (by decide) baseStats_115_57 plateStats_115_57 (by decide +kernel)
theorem groupStats_362_115_57 : statsWU 362 115 57 = (1045421, 218301357, 78023311, 54012829179) :=
  statsWU_of_cached (by decide) baseStats_115_57 plateStats_115_57 (by decide +kernel)
theorem groupStats_363_115_57 : statsWU 363 115 57 = (1048843, 219543543, 78285094, 54463742697) :=
  statsWU_of_cached (by decide) baseStats_115_57 plateStats_115_57 (by decide +kernel)
theorem groupStats_364_115_57 : statsWU 364 115 57 = (1052265, 220789151, 78546877, 54917144009) :=
  statsWU_of_cached (by decide) baseStats_115_57 plateStats_115_57 (by decide +kernel)
theorem groupStats_365_115_57 : statsWU 365 115 57 = (1055687, 222038181, 78808660, 55373039959) :=
  statsWU_of_cached (by decide) baseStats_115_57 plateStats_115_57 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularHigh7040

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularHigh7040

open BTree renaming node → n, leaf → l
private abbrev q1 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_115_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData176
def tailRank_115_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData78
theorem rank_eq_115_58 : buildWUTables 115 58 = (baseRank_115_58, tailRank_115_58) := by decide +kernel
private theorem baseStats_115_58 : tailBase 115 58 = (196765, 15896901, 13101127, 1389792259) := by decide +kernel
private theorem plateStats_115_58 : tailPlate 115 58 = (3422, 261783) := by decide +kernel
theorem groupStats_331_115_58 : statsWU 331 115 58 = (939339, 181490903, 69908038, 41231115081) :=
  statsWU_of_cached (by decide) baseStats_115_58 plateStats_115_58 (by decide +kernel)
theorem groupStats_332_115_58 : statsWU 332 115 58 = (942761, 182627007, 70169821, 41608301609) :=
  statsWU_of_cached (by decide) baseStats_115_58 plateStats_115_58 (by decide +kernel)
theorem groupStats_333_115_58 : statsWU 333 115 58 = (946183, 183766533, 70431604, 41987763767) :=
  statsWU_of_cached (by decide) baseStats_115_58 plateStats_115_58 (by decide +kernel)
theorem groupStats_334_115_58 : statsWU 334 115 58 = (949605, 184909481, 70693387, 42369508399) :=
  statsWU_of_cached (by decide) baseStats_115_58 plateStats_115_58 (by decide +kernel)
theorem groupStats_340_115_58 : statsWU 340 115 58 = (970137, 191839031, 72264085, 44708291409) :=
  statsWU_of_cached (by decide) baseStats_115_58 plateStats_115_58 (by decide +kernel)
theorem groupStats_341_115_58 : statsWU 341 115 58 = (973559, 193005933, 72525868, 45106204991) :=
  statsWU_of_cached (by decide) baseStats_115_58 plateStats_115_58 (by decide +kernel)
theorem groupStats_345_115_58 : statsWU 345 115 58 = (987247, 197707761, 73573000, 46721300019) :=
  statsWU_of_cached (by decide) baseStats_115_58 plateStats_115_58 (by decide +kernel)
theorem groupStats_346_115_58 : statsWU 346 115 58 = (990669, 198891773, 73834783, 47130968171) :=
  statsWU_of_cached (by decide) baseStats_115_58 plateStats_115_58 (by decide +kernel)
theorem groupStats_357_115_58 : statsWU 357 115 58 = (1028311, 212141757, 76714396, 51795338959) :=
  statsWU_of_cached (by decide) baseStats_115_58 plateStats_115_58 (by decide +kernel)
theorem groupStats_358_115_58 : statsWU 358 115 58 = (1031733, 213366833, 76976179, 52233916167) :=
  statsWU_of_cached (by decide) baseStats_115_58 plateStats_115_58 (by decide +kernel)
theorem groupStats_359_115_58 : statsWU 359 115 58 = (1035155, 214595331, 77237962, 52674946949) :=
  statsWU_of_cached (by decide) baseStats_115_58 plateStats_115_58 (by decide +kernel)
theorem groupStats_360_115_58 : statsWU 360 115 58 = (1038577, 215827251, 77499745, 53118438149) :=
  statsWU_of_cached (by decide) baseStats_115_58 plateStats_115_58 (by decide +kernel)
theorem groupStats_361_115_58 : statsWU 361 115 58 = (1041999, 217062593, 77761528, 53564396611) :=
  statsWU_of_cached (by decide) baseStats_115_58 plateStats_115_58 (by decide +kernel)
theorem groupStats_362_115_58 : statsWU 362 115 58 = (1045421, 218301357, 78023311, 54012829179) :=
  statsWU_of_cached (by decide) baseStats_115_58 plateStats_115_58 (by decide +kernel)
theorem groupStats_363_115_58 : statsWU 363 115 58 = (1048843, 219543543, 78285094, 54463742697) :=
  statsWU_of_cached (by decide) baseStats_115_58 plateStats_115_58 (by decide +kernel)
theorem groupStats_364_115_58 : statsWU 364 115 58 = (1052265, 220789151, 78546877, 54917144009) :=
  statsWU_of_cached (by decide) baseStats_115_58 plateStats_115_58 (by decide +kernel)
theorem groupStats_365_115_58 : statsWU 365 115 58 = (1055687, 222038181, 78808660, 55373039959) :=
  statsWU_of_cached (by decide) baseStats_115_58 plateStats_115_58 (by decide +kernel)

def baseRank_115_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData176
def tailRank_115_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData78
theorem rank_eq_115_59 : buildWUTables 115 59 = (baseRank_115_59, tailRank_115_59) := by decide +kernel
private theorem baseStats_115_59 : tailBase 115 59 = (196765, 15896901, 13101127, 1389792259) := by decide +kernel
private theorem plateStats_115_59 : tailPlate 115 59 = (3422, 261783) := by decide +kernel
theorem groupStats_357_115_59 : statsWU 357 115 59 = (1028311, 212141757, 76714396, 51795338959) :=
  statsWU_of_cached (by decide) baseStats_115_59 plateStats_115_59 (by decide +kernel)
theorem groupStats_358_115_59 : statsWU 358 115 59 = (1031733, 213366833, 76976179, 52233916167) :=
  statsWU_of_cached (by decide) baseStats_115_59 plateStats_115_59 (by decide +kernel)
theorem groupStats_359_115_59 : statsWU 359 115 59 = (1035155, 214595331, 77237962, 52674946949) :=
  statsWU_of_cached (by decide) baseStats_115_59 plateStats_115_59 (by decide +kernel)
theorem groupStats_360_115_59 : statsWU 360 115 59 = (1038577, 215827251, 77499745, 53118438149) :=
  statsWU_of_cached (by decide) baseStats_115_59 plateStats_115_59 (by decide +kernel)
theorem groupStats_361_115_59 : statsWU 361 115 59 = (1041999, 217062593, 77761528, 53564396611) :=
  statsWU_of_cached (by decide) baseStats_115_59 plateStats_115_59 (by decide +kernel)
theorem groupStats_362_115_59 : statsWU 362 115 59 = (1045421, 218301357, 78023311, 54012829179) :=
  statsWU_of_cached (by decide) baseStats_115_59 plateStats_115_59 (by decide +kernel)
theorem groupStats_363_115_59 : statsWU 363 115 59 = (1048843, 219543543, 78285094, 54463742697) :=
  statsWU_of_cached (by decide) baseStats_115_59 plateStats_115_59 (by decide +kernel)
theorem groupStats_364_115_59 : statsWU 364 115 59 = (1052265, 220789151, 78546877, 54917144009) :=
  statsWU_of_cached (by decide) baseStats_115_59 plateStats_115_59 (by decide +kernel)
theorem groupStats_365_115_59 : statsWU 365 115 59 = (1055687, 222038181, 78808660, 55373039959) :=
  statsWU_of_cached (by decide) baseStats_115_59 plateStats_115_59 (by decide +kernel)

def baseRank_115_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData176
def tailRank_115_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData78
theorem rank_eq_115_60 : buildWUTables 115 60 = (baseRank_115_60, tailRank_115_60) := by decide +kernel
private theorem baseStats_115_60 : tailBase 115 60 = (196765, 15896901, 13101127, 1389792259) := by decide +kernel
private theorem plateStats_115_60 : tailPlate 115 60 = (3422, 261783) := by decide +kernel
theorem groupStats_357_115_60 : statsWU 357 115 60 = (1028311, 212141757, 76714396, 51795338959) :=
  statsWU_of_cached (by decide) baseStats_115_60 plateStats_115_60 (by decide +kernel)
theorem groupStats_358_115_60 : statsWU 358 115 60 = (1031733, 213366833, 76976179, 52233916167) :=
  statsWU_of_cached (by decide) baseStats_115_60 plateStats_115_60 (by decide +kernel)
theorem groupStats_359_115_60 : statsWU 359 115 60 = (1035155, 214595331, 77237962, 52674946949) :=
  statsWU_of_cached (by decide) baseStats_115_60 plateStats_115_60 (by decide +kernel)
theorem groupStats_360_115_60 : statsWU 360 115 60 = (1038577, 215827251, 77499745, 53118438149) :=
  statsWU_of_cached (by decide) baseStats_115_60 plateStats_115_60 (by decide +kernel)
theorem groupStats_361_115_60 : statsWU 361 115 60 = (1041999, 217062593, 77761528, 53564396611) :=
  statsWU_of_cached (by decide) baseStats_115_60 plateStats_115_60 (by decide +kernel)
theorem groupStats_362_115_60 : statsWU 362 115 60 = (1045421, 218301357, 78023311, 54012829179) :=
  statsWU_of_cached (by decide) baseStats_115_60 plateStats_115_60 (by decide +kernel)
theorem groupStats_363_115_60 : statsWU 363 115 60 = (1048843, 219543543, 78285094, 54463742697) :=
  statsWU_of_cached (by decide) baseStats_115_60 plateStats_115_60 (by decide +kernel)
theorem groupStats_364_115_60 : statsWU 364 115 60 = (1052265, 220789151, 78546877, 54917144009) :=
  statsWU_of_cached (by decide) baseStats_115_60 plateStats_115_60 (by decide +kernel)
theorem groupStats_365_115_60 : statsWU 365 115 60 = (1055687, 222038181, 78808660, 55373039959) :=
  statsWU_of_cached (by decide) baseStats_115_60 plateStats_115_60 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularHigh7040

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularHigh7040

open BTree renaming node → n, leaf → l
private abbrev q2 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_115_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData176
def tailRank_115_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData78
theorem rank_eq_115_61 : buildWUTables 115 61 = (baseRank_115_61, tailRank_115_61) := by decide +kernel
private theorem baseStats_115_61 : tailBase 115 61 = (196765, 15896901, 13101127, 1389792259) := by decide +kernel
private theorem plateStats_115_61 : tailPlate 115 61 = (3422, 261783) := by decide +kernel
theorem groupStats_357_115_61 : statsWU 357 115 61 = (1028311, 212141757, 76714396, 51795338959) :=
  statsWU_of_cached (by decide) baseStats_115_61 plateStats_115_61 (by decide +kernel)
theorem groupStats_358_115_61 : statsWU 358 115 61 = (1031733, 213366833, 76976179, 52233916167) :=
  statsWU_of_cached (by decide) baseStats_115_61 plateStats_115_61 (by decide +kernel)
theorem groupStats_359_115_61 : statsWU 359 115 61 = (1035155, 214595331, 77237962, 52674946949) :=
  statsWU_of_cached (by decide) baseStats_115_61 plateStats_115_61 (by decide +kernel)
theorem groupStats_360_115_61 : statsWU 360 115 61 = (1038577, 215827251, 77499745, 53118438149) :=
  statsWU_of_cached (by decide) baseStats_115_61 plateStats_115_61 (by decide +kernel)
theorem groupStats_361_115_61 : statsWU 361 115 61 = (1041999, 217062593, 77761528, 53564396611) :=
  statsWU_of_cached (by decide) baseStats_115_61 plateStats_115_61 (by decide +kernel)
theorem groupStats_362_115_61 : statsWU 362 115 61 = (1045421, 218301357, 78023311, 54012829179) :=
  statsWU_of_cached (by decide) baseStats_115_61 plateStats_115_61 (by decide +kernel)
theorem groupStats_363_115_61 : statsWU 363 115 61 = (1048843, 219543543, 78285094, 54463742697) :=
  statsWU_of_cached (by decide) baseStats_115_61 plateStats_115_61 (by decide +kernel)
theorem groupStats_364_115_61 : statsWU 364 115 61 = (1052265, 220789151, 78546877, 54917144009) :=
  statsWU_of_cached (by decide) baseStats_115_61 plateStats_115_61 (by decide +kernel)
theorem groupStats_365_115_61 : statsWU 365 115 61 = (1055687, 222038181, 78808660, 55373039959) :=
  statsWU_of_cached (by decide) baseStats_115_61 plateStats_115_61 (by decide +kernel)

def baseRank_116_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData177
def tailRank_116_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData74
theorem rank_eq_116_56 : buildWUTables 116 56 = (baseRank_116_56, tailRank_116_56) := by decide +kernel
private theorem baseStats_116_56 : tailBase 116 56 = (201666, 16434620, 13534650, 1449341090) := by decide +kernel
private theorem plateStats_116_56 : tailPlate 116 56 = (3477, 268166) := by decide +kernel
theorem groupStats_337_116_56 : statsWU 337 116 56 = (973560, 191268611, 73067502, 44219344385) :=
  statsWU_of_cached (by decide) baseStats_116_56 plateStats_116_56 (by decide +kernel)
theorem groupStats_338_116_56 : statsWU 338 116 56 = (977037, 192443837, 73335668, 44616570773) :=
  statsWU_of_cached (by decide) baseStats_116_56 plateStats_116_56 (by decide +kernel)
theorem groupStats_341_116_56 : statsWU 341 116 56 = (987468, 195990377, 74140166, 45822401327) :=
  statsWU_of_cached (by decide) baseStats_116_56 plateStats_116_56 (by decide +kernel)
theorem groupStats_343_116_56 : statsWU 343 116 56 = (994422, 198372122, 74676498, 46638150728) :=
  statsWU_of_cached (by decide) baseStats_116_56 plateStats_116_56 (by decide +kernel)
theorem groupStats_344_116_56 : statsWU 344 116 56 = (997899, 199568210, 74944664, 47049605000) :=
  statsWU_of_cached (by decide) baseStats_116_56 plateStats_116_56 (by decide +kernel)
theorem groupStats_347_116_56 : statsWU 347 116 56 = (1008330, 203177336, 75749162, 48298369550) :=
  statsWU_of_cached (by decide) baseStats_116_56 plateStats_116_56 (by decide +kernel)
theorem groupStats_353_116_56 : statsWU 353 116 56 = (1029192, 210489467, 77358158, 50861332313) :=
  statsWU_of_cached (by decide) baseStats_116_56 plateStats_116_56 (by decide +kernel)
theorem groupStats_354_116_56 : statsWU 354 116 56 = (1032669, 211720325, 77626324, 51297056045) :=
  statsWU_of_cached (by decide) baseStats_116_56 plateStats_116_56 (by decide +kernel)
theorem groupStats_355_116_56 : statsWU 355 116 56 = (1036146, 212954660, 77894490, 51735244970) :=
  statsWU_of_cached (by decide) baseStats_116_56 plateStats_116_56 (by decide +kernel)
theorem groupStats_356_116_56 : statsWU 356 116 56 = (1039623, 214192472, 78162656, 52175906042) :=
  statsWU_of_cached (by decide) baseStats_116_56 plateStats_116_56 (by decide +kernel)
theorem groupStats_357_116_56 : statsWU 357 116 56 = (1043100, 215433761, 78430822, 52619046215) :=
  statsWU_of_cached (by decide) baseStats_116_56 plateStats_116_56 (by decide +kernel)
theorem groupStats_358_116_56 : statsWU 358 116 56 = (1046577, 216678527, 78698988, 53064672443) :=
  statsWU_of_cached (by decide) baseStats_116_56 plateStats_116_56 (by decide +kernel)
theorem groupStats_359_116_56 : statsWU 359 116 56 = (1050054, 217926770, 78967154, 53512791680) :=
  statsWU_of_cached (by decide) baseStats_116_56 plateStats_116_56 (by decide +kernel)
theorem groupStats_360_116_56 : statsWU 360 116 56 = (1053531, 219178490, 79235320, 53963410880) :=
  statsWU_of_cached (by decide) baseStats_116_56 plateStats_116_56 (by decide +kernel)
theorem groupStats_365_116_56 : statsWU 365 116 56 = (1070916, 225489245, 80576150, 56254249715) :=
  statsWU_of_cached (by decide) baseStats_116_56 plateStats_116_56 (by decide +kernel)

def baseRank_116_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData178
def tailRank_116_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData79
theorem rank_eq_116_57 : buildWUTables 116 57 = (baseRank_116_57, tailRank_116_57) := by decide +kernel
private theorem baseStats_116_57 : tailBase 116 57 = (201840, 16449670, 13554658, 1450691650) := by decide +kernel
private theorem plateStats_116_57 : tailPlate 116 57 = (3480, 268511) := by decide +kernel
theorem groupStats_337_116_57 : statsWU 337 116 57 = (974400, 191434510, 73164100, 44257597450) :=
  statsWU_of_cached (by decide) baseStats_116_57 plateStats_116_57 (by decide +kernel)
theorem groupStats_338_116_57 : statsWU 338 116 57 = (977880, 192610750, 73432611, 44655166570) :=
  statsWU_of_cached (by decide) baseStats_116_57 plateStats_116_57 (by decide +kernel)
theorem groupStats_343_116_57 : statsWU 343 116 57 = (995280, 198544150, 74775166, 46678490770) :=
  statsWU_of_cached (by decide) baseStats_116_57 plateStats_116_57 (by decide +kernel)
theorem groupStats_347_116_57 : statsWU 347 116 57 = (1009200, 203353510, 75849210, 48340142050) :=
  statsWU_of_cached (by decide) baseStats_116_57 plateStats_116_57 (by decide +kernel)
theorem groupStats_353_116_57 : statsWU 353 116 57 = (1030080, 210671950, 77460276, 50905316170) :=
  statsWU_of_cached (by decide) baseStats_116_57 plateStats_116_57 (by decide +kernel)
theorem groupStats_354_116_57 : statsWU 354 116 57 = (1033560, 211903870, 77728787, 51341415850) :=
  statsWU_of_cached (by decide) baseStats_116_57 plateStats_116_57 (by decide +kernel)
theorem groupStats_355_116_57 : statsWU 355 116 57 = (1037040, 213139270, 77997298, 51779982850) :=
  statsWU_of_cached (by decide) baseStats_116_57 plateStats_116_57 (by decide +kernel)
theorem groupStats_356_116_57 : statsWU 356 116 57 = (1040520, 214378150, 78265809, 52221024130) :=
  statsWU_of_cached (by decide) baseStats_116_57 plateStats_116_57 (by decide +kernel)
theorem groupStats_357_116_57 : statsWU 357 116 57 = (1044000, 215620510, 78534320, 52664546650) :=
  statsWU_of_cached (by decide) baseStats_116_57 plateStats_116_57 (by decide +kernel)
theorem groupStats_358_116_57 : statsWU 358 116 57 = (1047480, 216866350, 78802831, 53110557370) :=
  statsWU_of_cached (by decide) baseStats_116_57 plateStats_116_57 (by decide +kernel)
theorem groupStats_359_116_57 : statsWU 359 116 57 = (1050960, 218115670, 79071342, 53559063250) :=
  statsWU_of_cached (by decide) baseStats_116_57 plateStats_116_57 (by decide +kernel)
theorem groupStats_365_116_57 : statsWU 365 116 57 = (1071840, 225684670, 80682408, 56302886650) :=
  statsWU_of_cached (by decide) baseStats_116_57 plateStats_116_57 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularHigh7040

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularHigh7040

open BTree renaming node → n, leaf → l
private abbrev q3 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_116_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData179
def tailRank_116_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData83
theorem rank_eq_116_58 : buildWUTables 116 58 = (baseRank_116_58, tailRank_116_58) := by decide +kernel
private theorem baseStats_116_58 : tailBase 116 58 = (201898, 16454687, 13561386, 1451141875) := by decide +kernel
private theorem plateStats_116_58 : tailPlate 116 58 = (3481, 268627) := by decide +kernel
theorem groupStats_338_116_58 : statsWU 338 116 58 = (978161, 192666388, 73465207, 44668031874) :=
  statsWU_of_cached (by decide) baseStats_116_58 plateStats_116_58 (by decide +kernel)
theorem groupStats_342_116_58 : statsWU 342 116 58 = (992085, 197407510, 74539715, 46282401320) :=
  statsWU_of_cached (by decide) baseStats_116_58 plateStats_116_58 (by decide +kernel)
theorem groupStats_343_116_58 : statsWU 343 116 58 = (995566, 198601493, 74808342, 46691937489) :=
  statsWU_of_cached (by decide) baseStats_116_58 plateStats_116_58 (by decide +kernel)
theorem groupStats_347_116_58 : statsWU 347 116 58 = (1009490, 203412235, 75882850, 48354066255) :=
  statsWU_of_cached (by decide) baseStats_116_58 plateStats_116_58 (by decide +kernel)
theorem groupStats_353_116_58 : statsWU 353 116 58 = (1030376, 210732778, 77494612, 50919977494) :=
  statsWU_of_cached (by decide) baseStats_116_58 plateStats_116_58 (by decide +kernel)
theorem groupStats_354_116_58 : statsWU 354 116 58 = (1033857, 211965052, 77763239, 51356202490) :=
  statsWU_of_cached (by decide) baseStats_116_58 plateStats_116_58 (by decide +kernel)
theorem groupStats_355_116_58 : statsWU 355 116 58 = (1037338, 213200807, 78031866, 51794895515) :=
  statsWU_of_cached (by decide) baseStats_116_58 plateStats_116_58 (by decide +kernel)
theorem groupStats_356_116_58 : statsWU 356 116 58 = (1040819, 214440043, 78300493, 52236063531) :=
  statsWU_of_cached (by decide) baseStats_116_58 plateStats_116_58 (by decide +kernel)
theorem groupStats_357_116_58 : statsWU 357 116 58 = (1044300, 215682760, 78569120, 52679713500) :=
  statsWU_of_cached (by decide) baseStats_116_58 plateStats_116_58 (by decide +kernel)
theorem groupStats_358_116_58 : statsWU 358 116 58 = (1047781, 216928958, 78837747, 53125852384) :=
  statsWU_of_cached (by decide) baseStats_116_58 plateStats_116_58 (by decide +kernel)
theorem groupStats_359_116_58 : statsWU 359 116 58 = (1051262, 218178637, 79106374, 53574487145) :=
  statsWU_of_cached (by decide) baseStats_116_58 plateStats_116_58 (by decide +kernel)

def baseRank_116_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData179
def tailRank_116_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData83
theorem rank_eq_116_59 : buildWUTables 116 59 = (baseRank_116_59, tailRank_116_59) := by decide +kernel
private theorem baseStats_116_59 : tailBase 116 59 = (201898, 16454687, 13561386, 1451141875) := by decide +kernel
private theorem plateStats_116_59 : tailPlate 116 59 = (3481, 268627) := by decide +kernel
theorem groupStats_353_116_59 : statsWU 353 116 59 = (1030376, 210732778, 77494612, 50919977494) :=
  statsWU_of_cached (by decide) baseStats_116_59 plateStats_116_59 (by decide +kernel)
theorem groupStats_354_116_59 : statsWU 354 116 59 = (1033857, 211965052, 77763239, 51356202490) :=
  statsWU_of_cached (by decide) baseStats_116_59 plateStats_116_59 (by decide +kernel)
theorem groupStats_355_116_59 : statsWU 355 116 59 = (1037338, 213200807, 78031866, 51794895515) :=
  statsWU_of_cached (by decide) baseStats_116_59 plateStats_116_59 (by decide +kernel)
theorem groupStats_356_116_59 : statsWU 356 116 59 = (1040819, 214440043, 78300493, 52236063531) :=
  statsWU_of_cached (by decide) baseStats_116_59 plateStats_116_59 (by decide +kernel)
theorem groupStats_357_116_59 : statsWU 357 116 59 = (1044300, 215682760, 78569120, 52679713500) :=
  statsWU_of_cached (by decide) baseStats_116_59 plateStats_116_59 (by decide +kernel)
theorem groupStats_358_116_59 : statsWU 358 116 59 = (1047781, 216928958, 78837747, 53125852384) :=
  statsWU_of_cached (by decide) baseStats_116_59 plateStats_116_59 (by decide +kernel)
theorem groupStats_359_116_59 : statsWU 359 116 59 = (1051262, 218178637, 79106374, 53574487145) :=
  statsWU_of_cached (by decide) baseStats_116_59 plateStats_116_59 (by decide +kernel)

def baseRank_116_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData179
def tailRank_116_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData83
theorem rank_eq_116_60 : buildWUTables 116 60 = (baseRank_116_60, tailRank_116_60) := by decide +kernel
private theorem baseStats_116_60 : tailBase 116 60 = (201898, 16454687, 13561386, 1451141875) := by decide +kernel
private theorem plateStats_116_60 : tailPlate 116 60 = (3481, 268627) := by decide +kernel
theorem groupStats_353_116_60 : statsWU 353 116 60 = (1030376, 210732778, 77494612, 50919977494) :=
  statsWU_of_cached (by decide) baseStats_116_60 plateStats_116_60 (by decide +kernel)
theorem groupStats_354_116_60 : statsWU 354 116 60 = (1033857, 211965052, 77763239, 51356202490) :=
  statsWU_of_cached (by decide) baseStats_116_60 plateStats_116_60 (by decide +kernel)
theorem groupStats_355_116_60 : statsWU 355 116 60 = (1037338, 213200807, 78031866, 51794895515) :=
  statsWU_of_cached (by decide) baseStats_116_60 plateStats_116_60 (by decide +kernel)
theorem groupStats_356_116_60 : statsWU 356 116 60 = (1040819, 214440043, 78300493, 52236063531) :=
  statsWU_of_cached (by decide) baseStats_116_60 plateStats_116_60 (by decide +kernel)
theorem groupStats_357_116_60 : statsWU 357 116 60 = (1044300, 215682760, 78569120, 52679713500) :=
  statsWU_of_cached (by decide) baseStats_116_60 plateStats_116_60 (by decide +kernel)
theorem groupStats_358_116_60 : statsWU 358 116 60 = (1047781, 216928958, 78837747, 53125852384) :=
  statsWU_of_cached (by decide) baseStats_116_60 plateStats_116_60 (by decide +kernel)
theorem groupStats_359_116_60 : statsWU 359 116 60 = (1051262, 218178637, 79106374, 53574487145) :=
  statsWU_of_cached (by decide) baseStats_116_60 plateStats_116_60 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularHigh7040

end BundlePiece3

section BundlePiece4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularHigh7040

open BTree renaming node → n, leaf → l
private abbrev q4 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_116_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData179
def tailRank_116_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData83
theorem rank_eq_116_61 : buildWUTables 116 61 = (baseRank_116_61, tailRank_116_61) := by decide +kernel
private theorem baseStats_116_61 : tailBase 116 61 = (201898, 16454687, 13561386, 1451141875) := by decide +kernel
private theorem plateStats_116_61 : tailPlate 116 61 = (3481, 268627) := by decide +kernel
theorem groupStats_353_116_61 : statsWU 353 116 61 = (1030376, 210732778, 77494612, 50919977494) :=
  statsWU_of_cached (by decide) baseStats_116_61 plateStats_116_61 (by decide +kernel)
theorem groupStats_354_116_61 : statsWU 354 116 61 = (1033857, 211965052, 77763239, 51356202490) :=
  statsWU_of_cached (by decide) baseStats_116_61 plateStats_116_61 (by decide +kernel)
theorem groupStats_355_116_61 : statsWU 355 116 61 = (1037338, 213200807, 78031866, 51794895515) :=
  statsWU_of_cached (by decide) baseStats_116_61 plateStats_116_61 (by decide +kernel)
theorem groupStats_356_116_61 : statsWU 356 116 61 = (1040819, 214440043, 78300493, 52236063531) :=
  statsWU_of_cached (by decide) baseStats_116_61 plateStats_116_61 (by decide +kernel)
theorem groupStats_357_116_61 : statsWU 357 116 61 = (1044300, 215682760, 78569120, 52679713500) :=
  statsWU_of_cached (by decide) baseStats_116_61 plateStats_116_61 (by decide +kernel)
theorem groupStats_358_116_61 : statsWU 358 116 61 = (1047781, 216928958, 78837747, 53125852384) :=
  statsWU_of_cached (by decide) baseStats_116_61 plateStats_116_61 (by decide +kernel)
theorem groupStats_359_116_61 : statsWU 359 116 61 = (1051262, 218178637, 79106374, 53574487145) :=
  statsWU_of_cached (by decide) baseStats_116_61 plateStats_116_61 (by decide +kernel)

def baseRank_117_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData180
def tailRank_117_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData75
theorem rank_eq_117_56 : buildWUTables 117 56 = (baseRank_117_56, tailRank_117_56) := by decide +kernel
private theorem baseStats_117_56 : tailBase 117 56 = (206739, 16993828, 13989548, 1511634338) := by decide +kernel
private theorem plateStats_117_56 : tailPlate 117 56 = (3534, 274835) := by decide +kernel
theorem groupStats_348_117_56 : statsWU 348 117 56 = (1026627, 207617788, 77751268, 49509107690) :=
  statsWU_of_cached (by decide) baseStats_117_56 plateStats_117_56 (by decide +kernel)
theorem groupStats_349_117_56 : statsWU 349 117 56 = (1030161, 208851154, 78026103, 49939552424) :=
  statsWU_of_cached (by decide) baseStats_117_56 plateStats_117_56 (by decide +kernel)
theorem groupStats_350_117_56 : statsWU 350 117 56 = (1033695, 210088054, 78300938, 50372467424) :=
  statsWU_of_cached (by decide) baseStats_117_56 plateStats_117_56 (by decide +kernel)
theorem groupStats_351_117_56 : statsWU 351 117 56 = (1037229, 211328488, 78575773, 50807859758) :=
  statsWU_of_cached (by decide) baseStats_117_56 plateStats_117_56 (by decide +kernel)
theorem groupStats_352_117_56 : statsWU 352 117 56 = (1040763, 212572456, 78850608, 51245736494) :=
  statsWU_of_cached (by decide) baseStats_117_56 plateStats_117_56 (by decide +kernel)
theorem groupStats_353_117_56 : statsWU 353 117 56 = (1044297, 213819958, 79125443, 51686104700) :=
  statsWU_of_cached (by decide) baseStats_117_56 plateStats_117_56 (by decide +kernel)
theorem groupStats_354_117_56 : statsWU 354 117 56 = (1047831, 215070994, 79400278, 52128971444) :=
  statsWU_of_cached (by decide) baseStats_117_56 plateStats_117_56 (by decide +kernel)

def baseRank_117_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData181
def tailRank_117_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData80
theorem rank_eq_117_57 : buildWUTables 117 57 = (baseRank_117_57, tailRank_117_57) := by decide +kernel
private theorem baseStats_117_57 : tailBase 117 57 = (206973, 17014242, 14016570, 1513482102) := by decide +kernel
private theorem plateStats_117_57 : tailPlate 117 57 = (3538, 275297) := by decide +kernel
theorem groupStats_343_117_57 : statsWU 343 117 57 = (1010099, 201733222, 76508989, 47447470546) :=
  statsWU_of_cached (by decide) baseStats_117_57 plateStats_117_57 (by decide +kernel)
theorem groupStats_344_117_57 : statsWU 344 117 57 = (1013637, 202950294, 76784286, 47866143314) :=
  statsWU_of_cached (by decide) baseStats_117_57 plateStats_117_57 (by decide +kernel)
theorem groupStats_347_117_57 : statsWU 347 117 57 = (1024251, 206622738, 77610177, 49136816014) :=
  statsWU_of_cached (by decide) baseStats_117_57 plateStats_117_57 (by decide +kernel)
theorem groupStats_348_117_57 : statsWU 348 117 57 = (1027789, 207853962, 77885474, 49565281966) :=
  statsWU_of_cached (by decide) baseStats_117_57 plateStats_117_57 (by decide +kernel)
theorem groupStats_349_117_57 : statsWU 349 117 57 = (1031327, 209088724, 78160771, 49996213904) :=
  statsWU_of_cached (by decide) baseStats_117_57 plateStats_117_57 (by decide +kernel)
theorem groupStats_350_117_57 : statsWU 350 117 57 = (1034865, 210327024, 78436068, 50429618904) :=
  statsWU_of_cached (by decide) baseStats_117_57 plateStats_117_57 (by decide +kernel)
theorem groupStats_351_117_57 : statsWU 351 117 57 = (1038403, 211568862, 78711365, 50865504042) :=
  statsWU_of_cached (by decide) baseStats_117_57 plateStats_117_57 (by decide +kernel)
theorem groupStats_352_117_57 : statsWU 352 117 57 = (1041941, 212814238, 78986662, 51303876394) :=
  statsWU_of_cached (by decide) baseStats_117_57 plateStats_117_57 (by decide +kernel)
theorem groupStats_353_117_57 : statsWU 353 117 57 = (1045479, 214063152, 79261959, 51744743036) :=
  statsWU_of_cached (by decide) baseStats_117_57 plateStats_117_57 (by decide +kernel)
theorem groupStats_365_117_57 : statsWU 365 117 57 = (1087935, 229326084, 82565523, 57232273024) :=
  statsWU_of_cached (by decide) baseStats_117_57 plateStats_117_57 (by decide +kernel)
theorem groupStats_373_117_57 : statsWU 373 117 57 = (1116239, 239784412, 84767899, 61096773816) :=
  statsWU_of_cached (by decide) baseStats_117_57 plateStats_117_57 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularHigh7040

end BundlePiece4

section BundlePiece5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularHigh7040

open BTree renaming node → n, leaf → l
private abbrev q5 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_117_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData182
def tailRank_117_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData84
theorem rank_eq_117_58 : buildWUTables 117 58 = (baseRank_117_58, tailRank_117_58) := by decide +kernel
private theorem baseStats_117_58 : tailBase 117 58 = (207090, 17024450, 14030200, 1514406100) := by decide +kernel
private theorem plateStats_117_58 : tailPlate 117 58 = (3540, 275530) := by decide +kernel
theorem groupStats_343_117_58 : statsWU 343 117 58 = (1010670, 201847850, 76575510, 47474360620) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)
theorem groupStats_344_117_58 : statsWU 344 117 58 = (1014210, 203065610, 76851040, 47893270060) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)
theorem groupStats_347_117_58 : statsWU 347 117 58 = (1024830, 206740130, 77677630, 49164661060) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)
theorem groupStats_348_117_58 : statsWU 348 117 58 = (1028370, 207972050, 77953160, 49593369220) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)
theorem groupStats_349_117_58 : statsWU 349 117 58 = (1031910, 209207510, 78228690, 50024544760) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)
theorem groupStats_350_117_58 : statsWU 350 117 58 = (1035450, 210446510, 78504220, 50458194760) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)
theorem groupStats_351_117_58 : statsWU 351 117 58 = (1038990, 211689050, 78779750, 50894326300) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)
theorem groupStats_352_117_58 : statsWU 352 117 58 = (1042530, 212935130, 79055280, 51332946460) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)
theorem groupStats_353_117_58 : statsWU 353 117 58 = (1046070, 214184750, 79330810, 51774062320) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)
theorem groupStats_365_117_58 : statsWU 365 117 58 = (1088550, 229456310, 82637170, 57264694360) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)
theorem groupStats_372_117_58 : statsWU 372 117 58 = (1113330, 238600130, 84565880, 60638863060) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)
theorem groupStats_373_117_58 : statsWU 373 117 58 = (1116870, 239920550, 84841410, 61131379720) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)

def baseRank_117_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData182
def tailRank_117_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData84
theorem rank_eq_117_59 : buildWUTables 117 59 = (baseRank_117_59, tailRank_117_59) := by decide +kernel
private theorem baseStats_117_59 : tailBase 117 59 = (207090, 17024450, 14030200, 1514406100) := by decide +kernel
private theorem plateStats_117_59 : tailPlate 117 59 = (3540, 275530) := by decide +kernel
theorem groupStats_348_117_59 : statsWU 348 117 59 = (1028370, 207972050, 77953160, 49593369220) :=
  statsWU_of_cached (by decide) baseStats_117_59 plateStats_117_59 (by decide +kernel)
theorem groupStats_349_117_59 : statsWU 349 117 59 = (1031910, 209207510, 78228690, 50024544760) :=
  statsWU_of_cached (by decide) baseStats_117_59 plateStats_117_59 (by decide +kernel)
theorem groupStats_350_117_59 : statsWU 350 117 59 = (1035450, 210446510, 78504220, 50458194760) :=
  statsWU_of_cached (by decide) baseStats_117_59 plateStats_117_59 (by decide +kernel)
theorem groupStats_351_117_59 : statsWU 351 117 59 = (1038990, 211689050, 78779750, 50894326300) :=
  statsWU_of_cached (by decide) baseStats_117_59 plateStats_117_59 (by decide +kernel)
theorem groupStats_352_117_59 : statsWU 352 117 59 = (1042530, 212935130, 79055280, 51332946460) :=
  statsWU_of_cached (by decide) baseStats_117_59 plateStats_117_59 (by decide +kernel)
theorem groupStats_353_117_59 : statsWU 353 117 59 = (1046070, 214184750, 79330810, 51774062320) :=
  statsWU_of_cached (by decide) baseStats_117_59 plateStats_117_59 (by decide +kernel)
theorem groupStats_372_117_59 : statsWU 372 117 59 = (1113330, 238600130, 84565880, 60638863060) :=
  statsWU_of_cached (by decide) baseStats_117_59 plateStats_117_59 (by decide +kernel)
theorem groupStats_373_117_59 : statsWU 373 117 59 = (1116870, 239920550, 84841410, 61131379720) :=
  statsWU_of_cached (by decide) baseStats_117_59 plateStats_117_59 (by decide +kernel)

def baseRank_117_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData182
def tailRank_117_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData84
theorem rank_eq_117_60 : buildWUTables 117 60 = (baseRank_117_60, tailRank_117_60) := by decide +kernel
private theorem baseStats_117_60 : tailBase 117 60 = (207090, 17024450, 14030200, 1514406100) := by decide +kernel
private theorem plateStats_117_60 : tailPlate 117 60 = (3540, 275530) := by decide +kernel
theorem groupStats_348_117_60 : statsWU 348 117 60 = (1028370, 207972050, 77953160, 49593369220) :=
  statsWU_of_cached (by decide) baseStats_117_60 plateStats_117_60 (by decide +kernel)
theorem groupStats_349_117_60 : statsWU 349 117 60 = (1031910, 209207510, 78228690, 50024544760) :=
  statsWU_of_cached (by decide) baseStats_117_60 plateStats_117_60 (by decide +kernel)
theorem groupStats_350_117_60 : statsWU 350 117 60 = (1035450, 210446510, 78504220, 50458194760) :=
  statsWU_of_cached (by decide) baseStats_117_60 plateStats_117_60 (by decide +kernel)
theorem groupStats_351_117_60 : statsWU 351 117 60 = (1038990, 211689050, 78779750, 50894326300) :=
  statsWU_of_cached (by decide) baseStats_117_60 plateStats_117_60 (by decide +kernel)
theorem groupStats_352_117_60 : statsWU 352 117 60 = (1042530, 212935130, 79055280, 51332946460) :=
  statsWU_of_cached (by decide) baseStats_117_60 plateStats_117_60 (by decide +kernel)
theorem groupStats_353_117_60 : statsWU 353 117 60 = (1046070, 214184750, 79330810, 51774062320) :=
  statsWU_of_cached (by decide) baseStats_117_60 plateStats_117_60 (by decide +kernel)
theorem groupStats_372_117_60 : statsWU 372 117 60 = (1113330, 238600130, 84565880, 60638863060) :=
  statsWU_of_cached (by decide) baseStats_117_60 plateStats_117_60 (by decide +kernel)
theorem groupStats_373_117_60 : statsWU 373 117 60 = (1116870, 239920550, 84841410, 61131379720) :=
  statsWU_of_cached (by decide) baseStats_117_60 plateStats_117_60 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularHigh7040

end BundlePiece5

section BundlePiece6

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularHigh7040

open BTree renaming node → n, leaf → l
private abbrev q6 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_117_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData182
def tailRank_117_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData84
theorem rank_eq_117_61 : buildWUTables 117 61 = (baseRank_117_61, tailRank_117_61) := by decide +kernel
private theorem baseStats_117_61 : tailBase 117 61 = (207090, 17024450, 14030200, 1514406100) := by decide +kernel
private theorem plateStats_117_61 : tailPlate 117 61 = (3540, 275530) := by decide +kernel
theorem groupStats_348_117_61 : statsWU 348 117 61 = (1028370, 207972050, 77953160, 49593369220) :=
  statsWU_of_cached (by decide) baseStats_117_61 plateStats_117_61 (by decide +kernel)
theorem groupStats_349_117_61 : statsWU 349 117 61 = (1031910, 209207510, 78228690, 50024544760) :=
  statsWU_of_cached (by decide) baseStats_117_61 plateStats_117_61 (by decide +kernel)
theorem groupStats_350_117_61 : statsWU 350 117 61 = (1035450, 210446510, 78504220, 50458194760) :=
  statsWU_of_cached (by decide) baseStats_117_61 plateStats_117_61 (by decide +kernel)
theorem groupStats_351_117_61 : statsWU 351 117 61 = (1038990, 211689050, 78779750, 50894326300) :=
  statsWU_of_cached (by decide) baseStats_117_61 plateStats_117_61 (by decide +kernel)
theorem groupStats_352_117_61 : statsWU 352 117 61 = (1042530, 212935130, 79055280, 51332946460) :=
  statsWU_of_cached (by decide) baseStats_117_61 plateStats_117_61 (by decide +kernel)
theorem groupStats_353_117_61 : statsWU 353 117 61 = (1046070, 214184750, 79330810, 51774062320) :=
  statsWU_of_cached (by decide) baseStats_117_61 plateStats_117_61 (by decide +kernel)
theorem groupStats_372_117_61 : statsWU 372 117 61 = (1113330, 238600130, 84565880, 60638863060) :=
  statsWU_of_cached (by decide) baseStats_117_61 plateStats_117_61 (by decide +kernel)
theorem groupStats_373_117_61 : statsWU 373 117 61 = (1116870, 239920550, 84841410, 61131379720) :=
  statsWU_of_cached (by decide) baseStats_117_61 plateStats_117_61 (by decide +kernel)

def baseRank_118_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData184
def tailRank_118_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData81
theorem rank_eq_118_57 : buildWUTables 118 57 = (baseRank_118_57, tailRank_118_57) := by decide +kernel
private theorem baseStats_118_57 : tailBase 118 57 = (212164, 17590733, 14486921, 1578200793) := by decide +kernel
private theorem plateStats_118_57 : tailPlate 118 57 = (3596, 282141) := by decide +kernel
theorem groupStats_342_118_57 : statsWU 342 118 57 = (1021264, 203683733, 77968646, 47792913993) :=
  statsWU_of_cached (by decide) baseStats_118_57 plateStats_118_57 (by decide +kernel)
theorem groupStats_343_118_57 : statsWU 343 118 57 = (1024860, 204917161, 78250787, 48215979797) :=
  statsWU_of_cached (by decide) baseStats_118_57 plateStats_118_57 (by decide +kernel)
theorem groupStats_344_118_57 : statsWU 344 118 57 = (1028456, 206154185, 78532928, 48641516053) :=
  statsWU_of_cached (by decide) baseStats_118_57 plateStats_118_57 (by decide +kernel)
theorem groupStats_345_118_57 : statsWU 345 118 57 = (1032052, 207394805, 78815069, 49069529953) :=
  statsWU_of_cached (by decide) baseStats_118_57 plateStats_118_57 (by decide +kernel)
theorem groupStats_346_118_57 : statsWU 346 118 57 = (1035648, 208639021, 79097210, 49500028689) :=
  statsWU_of_cached (by decide) baseStats_118_57 plateStats_118_57 (by decide +kernel)
theorem groupStats_347_118_57 : statsWU 347 118 57 = (1039244, 209886833, 79379351, 49933019453) :=
  statsWU_of_cached (by decide) baseStats_118_57 plateStats_118_57 (by decide +kernel)
theorem groupStats_348_118_57 : statsWU 348 118 57 = (1042840, 211138241, 79661492, 50368509437) :=
  statsWU_of_cached (by decide) baseStats_118_57 plateStats_118_57 (by decide +kernel)
theorem groupStats_349_118_57 : statsWU 349 118 57 = (1046436, 212393245, 79943633, 50806505833) :=
  statsWU_of_cached (by decide) baseStats_118_57 plateStats_118_57 (by decide +kernel)
theorem groupStats_366_118_57 : statsWU 366 118 57 = (1107568, 234278501, 84740030, 58642894649) :=
  statsWU_of_cached (by decide) baseStats_118_57 plateStats_118_57 (by decide +kernel)
theorem groupStats_367_118_57 : statsWU 367 118 57 = (1111164, 235598233, 85022171, 59127236293) :=
  statsWU_of_cached (by decide) baseStats_118_57 plateStats_118_57 (by decide +kernel)
theorem groupStats_368_118_57 : statsWU 368 118 57 = (1114760, 236921561, 85304312, 59614220997) :=
  statsWU_of_cached (by decide) baseStats_118_57 plateStats_118_57 (by decide +kernel)
theorem groupStats_376_118_57 : statsWU 376 118 57 = (1143528, 247637641, 87561440, 63606111829) :=
  statsWU_of_cached (by decide) baseStats_118_57 plateStats_118_57 (by decide +kernel)
theorem groupStats_377_118_57 : statsWU 377 118 57 = (1147124, 248993333, 87843581, 64117207713) :=
  statsWU_of_cached (by decide) baseStats_118_57 plateStats_118_57 (by decide +kernel)
theorem groupStats_378_118_57 : statsWU 378 118 57 = (1150720, 250352621, 88125722, 64631018577) :=
  statsWU_of_cached (by decide) baseStats_118_57 plateStats_118_57 (by decide +kernel)

def baseRank_118_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData185
def tailRank_118_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData85
theorem rank_eq_118_58 : buildWUTables 118 58 = (baseRank_118_58, tailRank_118_58) := by decide +kernel
private theorem baseStats_118_58 : tailBase 118 58 = (212341, 17606308, 14507628, 1579622694) := by decide +kernel
private theorem plateStats_118_58 : tailPlate 118 58 = (3599, 282492) := by decide +kernel
theorem groupStats_342_118_58 : statsWU 342 118 58 = (1022116, 203854558, 78068328, 47832890994) :=
  statsWU_of_cached (by decide) baseStats_118_58 plateStats_118_58 (by decide +kernel)
theorem groupStats_343_118_58 : statsWU 343 118 58 = (1025715, 205089015, 78350820, 48256309745) :=
  statsWU_of_cached (by decide) baseStats_118_58 plateStats_118_58 (by decide +kernel)
theorem groupStats_344_118_58 : statsWU 344 118 58 = (1029314, 206327071, 78633312, 48682201009) :=
  statsWU_of_cached (by decide) baseStats_118_58 plateStats_118_58 (by decide +kernel)
theorem groupStats_345_118_58 : statsWU 345 118 58 = (1032913, 207568726, 78915804, 49110571984) :=
  statsWU_of_cached (by decide) baseStats_118_58 plateStats_118_58 (by decide +kernel)
theorem groupStats_346_118_58 : statsWU 346 118 58 = (1036512, 208813980, 79198296, 49541429868) :=
  statsWU_of_cached (by decide) baseStats_118_58 plateStats_118_58 (by decide +kernel)
theorem groupStats_347_118_58 : statsWU 347 118 58 = (1040111, 210062833, 79480788, 49974781859) :=
  statsWU_of_cached (by decide) baseStats_118_58 plateStats_118_58 (by decide +kernel)
theorem groupStats_348_118_58 : statsWU 348 118 58 = (1043710, 211315285, 79763280, 50410635155) :=
  statsWU_of_cached (by decide) baseStats_118_58 plateStats_118_58 (by decide +kernel)
theorem groupStats_365_118_58 : statsWU 365 118 58 = (1104893, 233157616, 84565644, 58209815714) :=
  statsWU_of_cached (by decide) baseStats_118_58 plateStats_118_58 (by decide +kernel)
theorem groupStats_366_118_58 : statsWU 366 118 58 = (1108492, 234474850, 84848136, 58691923358) :=
  statsWU_of_cached (by decide) baseStats_118_58 plateStats_118_58 (by decide +kernel)
theorem groupStats_367_118_58 : statsWU 367 118 58 = (1112091, 235795683, 85130628, 59176669069) :=
  statsWU_of_cached (by decide) baseStats_118_58 plateStats_118_58 (by decide +kernel)
theorem groupStats_368_118_58 : statsWU 368 118 58 = (1115690, 237120115, 85413120, 59664060045) :=
  statsWU_of_cached (by decide) baseStats_118_58 plateStats_118_58 (by decide +kernel)
theorem groupStats_376_118_58 : statsWU 376 118 58 = (1144482, 247845135, 87673056, 63659281153) :=
  statsWU_of_cached (by decide) baseStats_118_58 plateStats_118_58 (by decide +kernel)
theorem groupStats_377_118_58 : statsWU 377 118 58 = (1148081, 249201958, 87955548, 64170803424) :=
  statsWU_of_cached (by decide) baseStats_118_58 plateStats_118_58 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularHigh7040

end BundlePiece6

section BundlePiece7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularHigh7040

open BTree renaming node → n, leaf → l
private abbrev q7 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_118_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData186
def tailRank_118_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData89
theorem rank_eq_118_59 : buildWUTables 118 59 = (baseRank_118_59, tailRank_118_59) := by decide +kernel
private theorem baseStats_118_59 : tailBase 118 59 = (212400, 17611500, 14514590, 1580096700) := by decide +kernel
private theorem plateStats_118_59 : tailPlate 118 59 = (3600, 282610) := by decide +kernel
theorem groupStats_341_118_59 : statsWU 341 118 59 = (1018800, 202680300, 77819230, 47425146300) :=
  statsWU_of_cached (by decide) baseStats_118_59 plateStats_118_59 (by decide +kernel)
theorem groupStats_342_118_59 : statsWU 342 118 59 = (1022400, 203911500, 78101840, 47846216700) :=
  statsWU_of_cached (by decide) baseStats_118_59 plateStats_118_59 (by decide +kernel)
theorem groupStats_343_118_59 : statsWU 343 118 59 = (1026000, 205146300, 78384450, 48269753100) :=
  statsWU_of_cached (by decide) baseStats_118_59 plateStats_118_59 (by decide +kernel)
theorem groupStats_344_118_59 : statsWU 344 118 59 = (1029600, 206384700, 78667060, 48695762700) :=
  statsWU_of_cached (by decide) baseStats_118_59 plateStats_118_59 (by decide +kernel)
theorem groupStats_345_118_59 : statsWU 345 118 59 = (1033200, 207626700, 78949670, 49124252700) :=
  statsWU_of_cached (by decide) baseStats_118_59 plateStats_118_59 (by decide +kernel)
theorem groupStats_346_118_59 : statsWU 346 118 59 = (1036800, 208872300, 79232280, 49555230300) :=
  statsWU_of_cached (by decide) baseStats_118_59 plateStats_118_59 (by decide +kernel)
theorem groupStats_347_118_59 : statsWU 347 118 59 = (1040400, 210121500, 79514890, 49988702700) :=
  statsWU_of_cached (by decide) baseStats_118_59 plateStats_118_59 (by decide +kernel)
theorem groupStats_348_118_59 : statsWU 348 118 59 = (1044000, 211374300, 79797500, 50424677100) :=
  statsWU_of_cached (by decide) baseStats_118_59 plateStats_118_59 (by decide +kernel)
theorem groupStats_365_118_59 : statsWU 365 118 59 = (1105200, 233222700, 84601870, 58226024700) :=
  statsWU_of_cached (by decide) baseStats_118_59 plateStats_118_59 (by decide +kernel)
theorem groupStats_366_118_59 : statsWU 366 118 59 = (1108800, 234540300, 84884480, 58708266300) :=
  statsWU_of_cached (by decide) baseStats_118_59 plateStats_118_59 (by decide +kernel)
theorem groupStats_367_118_59 : statsWU 367 118 59 = (1112400, 235861500, 85167090, 59193146700) :=
  statsWU_of_cached (by decide) baseStats_118_59 plateStats_118_59 (by decide +kernel)
theorem groupStats_368_118_59 : statsWU 368 118 59 = (1116000, 237186300, 85449700, 59680673100) :=
  statsWU_of_cached (by decide) baseStats_118_59 plateStats_118_59 (by decide +kernel)
theorem groupStats_376_118_59 : statsWU 376 118 59 = (1144800, 247914300, 87710580, 63677004300) :=
  statsWU_of_cached (by decide) baseStats_118_59 plateStats_118_59 (by decide +kernel)

def baseRank_118_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData186
def tailRank_118_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData89
theorem rank_eq_118_60 : buildWUTables 118 60 = (baseRank_118_60, tailRank_118_60) := by decide +kernel
private theorem baseStats_118_60 : tailBase 118 60 = (212400, 17611500, 14514590, 1580096700) := by decide +kernel
private theorem plateStats_118_60 : tailPlate 118 60 = (3600, 282610) := by decide +kernel
theorem groupStats_341_118_60 : statsWU 341 118 60 = (1018800, 202680300, 77819230, 47425146300) :=
  statsWU_of_cached (by decide) baseStats_118_60 plateStats_118_60 (by decide +kernel)
theorem groupStats_342_118_60 : statsWU 342 118 60 = (1022400, 203911500, 78101840, 47846216700) :=
  statsWU_of_cached (by decide) baseStats_118_60 plateStats_118_60 (by decide +kernel)
theorem groupStats_343_118_60 : statsWU 343 118 60 = (1026000, 205146300, 78384450, 48269753100) :=
  statsWU_of_cached (by decide) baseStats_118_60 plateStats_118_60 (by decide +kernel)
theorem groupStats_344_118_60 : statsWU 344 118 60 = (1029600, 206384700, 78667060, 48695762700) :=
  statsWU_of_cached (by decide) baseStats_118_60 plateStats_118_60 (by decide +kernel)
theorem groupStats_345_118_60 : statsWU 345 118 60 = (1033200, 207626700, 78949670, 49124252700) :=
  statsWU_of_cached (by decide) baseStats_118_60 plateStats_118_60 (by decide +kernel)
theorem groupStats_346_118_60 : statsWU 346 118 60 = (1036800, 208872300, 79232280, 49555230300) :=
  statsWU_of_cached (by decide) baseStats_118_60 plateStats_118_60 (by decide +kernel)
theorem groupStats_347_118_60 : statsWU 347 118 60 = (1040400, 210121500, 79514890, 49988702700) :=
  statsWU_of_cached (by decide) baseStats_118_60 plateStats_118_60 (by decide +kernel)
theorem groupStats_348_118_60 : statsWU 348 118 60 = (1044000, 211374300, 79797500, 50424677100) :=
  statsWU_of_cached (by decide) baseStats_118_60 plateStats_118_60 (by decide +kernel)
theorem groupStats_364_118_60 : statsWU 364 118 60 = (1101600, 231908700, 84319260, 57746414700) :=
  statsWU_of_cached (by decide) baseStats_118_60 plateStats_118_60 (by decide +kernel)
theorem groupStats_365_118_60 : statsWU 365 118 60 = (1105200, 233222700, 84601870, 58226024700) :=
  statsWU_of_cached (by decide) baseStats_118_60 plateStats_118_60 (by decide +kernel)
theorem groupStats_366_118_60 : statsWU 366 118 60 = (1108800, 234540300, 84884480, 58708266300) :=
  statsWU_of_cached (by decide) baseStats_118_60 plateStats_118_60 (by decide +kernel)
theorem groupStats_367_118_60 : statsWU 367 118 60 = (1112400, 235861500, 85167090, 59193146700) :=
  statsWU_of_cached (by decide) baseStats_118_60 plateStats_118_60 (by decide +kernel)
theorem groupStats_368_118_60 : statsWU 368 118 60 = (1116000, 237186300, 85449700, 59680673100) :=
  statsWU_of_cached (by decide) baseStats_118_60 plateStats_118_60 (by decide +kernel)

def baseRank_118_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData186
def tailRank_118_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData89
theorem rank_eq_118_61 : buildWUTables 118 61 = (baseRank_118_61, tailRank_118_61) := by decide +kernel
private theorem baseStats_118_61 : tailBase 118 61 = (212400, 17611500, 14514590, 1580096700) := by decide +kernel
private theorem plateStats_118_61 : tailPlate 118 61 = (3600, 282610) := by decide +kernel
theorem groupStats_341_118_61 : statsWU 341 118 61 = (1018800, 202680300, 77819230, 47425146300) :=
  statsWU_of_cached (by decide) baseStats_118_61 plateStats_118_61 (by decide +kernel)
theorem groupStats_342_118_61 : statsWU 342 118 61 = (1022400, 203911500, 78101840, 47846216700) :=
  statsWU_of_cached (by decide) baseStats_118_61 plateStats_118_61 (by decide +kernel)
theorem groupStats_343_118_61 : statsWU 343 118 61 = (1026000, 205146300, 78384450, 48269753100) :=
  statsWU_of_cached (by decide) baseStats_118_61 plateStats_118_61 (by decide +kernel)
theorem groupStats_344_118_61 : statsWU 344 118 61 = (1029600, 206384700, 78667060, 48695762700) :=
  statsWU_of_cached (by decide) baseStats_118_61 plateStats_118_61 (by decide +kernel)
theorem groupStats_345_118_61 : statsWU 345 118 61 = (1033200, 207626700, 78949670, 49124252700) :=
  statsWU_of_cached (by decide) baseStats_118_61 plateStats_118_61 (by decide +kernel)
theorem groupStats_346_118_61 : statsWU 346 118 61 = (1036800, 208872300, 79232280, 49555230300) :=
  statsWU_of_cached (by decide) baseStats_118_61 plateStats_118_61 (by decide +kernel)
theorem groupStats_347_118_61 : statsWU 347 118 61 = (1040400, 210121500, 79514890, 49988702700) :=
  statsWU_of_cached (by decide) baseStats_118_61 plateStats_118_61 (by decide +kernel)
theorem groupStats_348_118_61 : statsWU 348 118 61 = (1044000, 211374300, 79797500, 50424677100) :=
  statsWU_of_cached (by decide) baseStats_118_61 plateStats_118_61 (by decide +kernel)
theorem groupStats_364_118_61 : statsWU 364 118 61 = (1101600, 231908700, 84319260, 57746414700) :=
  statsWU_of_cached (by decide) baseStats_118_61 plateStats_118_61 (by decide +kernel)
theorem groupStats_365_118_61 : statsWU 365 118 61 = (1105200, 233222700, 84601870, 58226024700) :=
  statsWU_of_cached (by decide) baseStats_118_61 plateStats_118_61 (by decide +kernel)
theorem groupStats_366_118_61 : statsWU 366 118 61 = (1108800, 234540300, 84884480, 58708266300) :=
  statsWU_of_cached (by decide) baseStats_118_61 plateStats_118_61 (by decide +kernel)
theorem groupStats_367_118_61 : statsWU 367 118 61 = (1112400, 235861500, 85167090, 59193146700) :=
  statsWU_of_cached (by decide) baseStats_118_61 plateStats_118_61 (by decide +kernel)
theorem groupStats_368_118_61 : statsWU 368 118 61 = (1116000, 237186300, 85449700, 59680673100) :=
  statsWU_of_cached (by decide) baseStats_118_61 plateStats_118_61 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularHigh7040

end BundlePiece7
