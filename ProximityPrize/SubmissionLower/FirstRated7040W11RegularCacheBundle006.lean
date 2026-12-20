import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle005
import ProximityPrize.SubmissionLower.AnchorStatsTail7034
import ProximityPrize.SubmissionLower.PackedRankData7040Part003
import ProximityPrize.SubmissionLower.PackedRankData7040Part001

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

open BTree renaming node → n, leaf → l
private abbrev q0 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_112_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData169
def tailRank_112_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData70
theorem rank_eq_112_57 : buildWUTables 112 57 = (baseRank_112_57, tailRank_112_57) := by decide +kernel
private theorem baseStats_112_57 : tailBase 112 57 = (181944, 14312928, 11796568, 1218478968) := by decide +kernel
private theorem plateStats_112_57 : tailPlate 112 57 = (3249, 242060) := by decide +kernel
theorem groupStats_319_112_57 : statsWU 319 112 57 = (857736, 159946104, 62145048, 35038827504) :=
  statsWU_of_cached (by decide) baseStats_112_57 plateStats_112_57 (by decide +kernel)
theorem groupStats_321_112_57 : statsWU 321 112 57 = (864234, 162028713, 62629168, 35706305313) :=
  statsWU_of_cached (by decide) baseStats_112_57 plateStats_112_57 (by decide +kernel)
theorem groupStats_322_112_57 : statsWU 322 112 57 = (867483, 163074891, 62871228, 36043174629) :=
  statsWU_of_cached (by decide) baseStats_112_57 plateStats_112_57 (by decide +kernel)
theorem groupStats_323_112_57 : statsWU 323 112 57 = (870732, 164124318, 63113288, 36382139550) :=
  statsWU_of_cached (by decide) baseStats_112_57 plateStats_112_57 (by decide +kernel)
theorem groupStats_324_112_57 : statsWU 324 112 57 = (873981, 165176994, 63355348, 36723206574) :=
  statsWU_of_cached (by decide) baseStats_112_57 plateStats_112_57 (by decide +kernel)
theorem groupStats_327_112_57 : statsWU 327 112 57 = (883728, 168354516, 64081528, 37759085244) :=
  statsWU_of_cached (by decide) baseStats_112_57 plateStats_112_57 (by decide +kernel)
theorem groupStats_341_112_57 : statsWU 341 112 57 = (929214, 183569583, 67470368, 42849264303) :=
  statsWU_of_cached (by decide) baseStats_112_57 plateStats_112_57 (by decide +kernel)
theorem groupStats_342_112_57 : statsWU 342 112 57 = (932463, 184680741, 67712428, 43229280339) :=
  statsWU_of_cached (by decide) baseStats_112_57 plateStats_112_57 (by decide +kernel)

def baseRank_112_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData169
def tailRank_112_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData70
theorem rank_eq_112_58 : buildWUTables 112 58 = (baseRank_112_58, tailRank_112_58) := by decide +kernel
private theorem baseStats_112_58 : tailBase 112 58 = (181944, 14312928, 11796568, 1218478968) := by decide +kernel
private theorem plateStats_112_58 : tailPlate 112 58 = (3249, 242060) := by decide +kernel
theorem groupStats_319_112_58 : statsWU 319 112 58 = (857736, 159946104, 62145048, 35038827504) :=
  statsWU_of_cached (by decide) baseStats_112_58 plateStats_112_58 (by decide +kernel)
theorem groupStats_321_112_58 : statsWU 321 112 58 = (864234, 162028713, 62629168, 35706305313) :=
  statsWU_of_cached (by decide) baseStats_112_58 plateStats_112_58 (by decide +kernel)
theorem groupStats_322_112_58 : statsWU 322 112 58 = (867483, 163074891, 62871228, 36043174629) :=
  statsWU_of_cached (by decide) baseStats_112_58 plateStats_112_58 (by decide +kernel)
theorem groupStats_323_112_58 : statsWU 323 112 58 = (870732, 164124318, 63113288, 36382139550) :=
  statsWU_of_cached (by decide) baseStats_112_58 plateStats_112_58 (by decide +kernel)
theorem groupStats_324_112_58 : statsWU 324 112 58 = (873981, 165176994, 63355348, 36723206574) :=
  statsWU_of_cached (by decide) baseStats_112_58 plateStats_112_58 (by decide +kernel)
theorem groupStats_327_112_58 : statsWU 327 112 58 = (883728, 168354516, 64081528, 37759085244) :=
  statsWU_of_cached (by decide) baseStats_112_58 plateStats_112_58 (by decide +kernel)
theorem groupStats_341_112_58 : statsWU 341 112 58 = (929214, 183569583, 67470368, 42849264303) :=
  statsWU_of_cached (by decide) baseStats_112_58 plateStats_112_58 (by decide +kernel)
theorem groupStats_342_112_58 : statsWU 342 112 58 = (932463, 184680741, 67712428, 43229280339) :=
  statsWU_of_cached (by decide) baseStats_112_58 plateStats_112_58 (by decide +kernel)

def baseRank_113_55 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData170
def tailRank_113_55 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData68
theorem rank_eq_113_55 : buildWUTables 113 55 = (baseRank_113_55, tailRank_113_55) := by decide +kernel
private theorem baseStats_113_55 : tailBase 113 55 = (186676, 14816788, 12206264, 1272687584) := by decide +kernel
private theorem plateStats_113_55 : tailPlate 113 55 = (3304, 248276) := by decide +kernel
theorem groupStats_319_113_55 : statsWU 319 113 55 = (870604, 162545236, 63599396, 35624111264) :=
  statsWU_of_cached (by decide) baseStats_113_55 plateStats_113_55 (by decide +kernel)
theorem groupStats_320_113_55 : statsWU 320 113 55 = (873908, 163602516, 63847672, 35962440864) :=
  statsWU_of_cached (by decide) baseStats_113_55 plateStats_113_55 (by decide +kernel)
theorem groupStats_321_113_55 : statsWU 321 113 55 = (877212, 164663100, 64095948, 36302888328) :=
  statsWU_of_cached (by decide) baseStats_113_55 plateStats_113_55 (by decide +kernel)
theorem groupStats_322_113_55 : statsWU 322 113 55 = (880516, 165726988, 64344224, 36645460264) :=
  statsWU_of_cached (by decide) baseStats_113_55 plateStats_113_55 (by decide +kernel)
theorem groupStats_323_113_55 : statsWU 323 113 55 = (883820, 166794180, 64592500, 36990163280) :=
  statsWU_of_cached (by decide) baseStats_113_55 plateStats_113_55 (by decide +kernel)
theorem groupStats_338_113_55 : statsWU 338 113 55 = (933380, 183198540, 68316640, 42420931560) :=
  statsWU_of_cached (by decide) baseStats_113_55 plateStats_113_55 (by decide +kernel)
theorem groupStats_339_113_55 : statsWU 339 113 55 = (936684, 184318596, 68564916, 42800630544) :=
  statsWU_of_cached (by decide) baseStats_113_55 plateStats_113_55 (by decide +kernel)


end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

open BTree renaming node → n, leaf → l
private abbrev q1 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_113_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData171
def tailRank_113_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData71
theorem rank_eq_113_56 : buildWUTables 113 56 = (baseRank_113_56, tailRank_113_56) := by decide +kernel
private theorem baseStats_113_56 : tailBase 113 56 = (186789, 14826308, 12218976, 1273519688) := by decide +kernel
private theorem plateStats_113_56 : tailPlate 113 56 = (3306, 248501) := by decide +kernel
theorem groupStats_319_113_56 : statsWU 319 113 56 = (871131, 162644180, 63658683, 35645737208) :=
  statsWU_of_cached (by decide) baseStats_113_56 plateStats_113_56 (by decide +kernel)
theorem groupStats_320_113_56 : statsWU 320 113 56 = (874437, 163702100, 63907184, 35984271608) :=
  statsWU_of_cached (by decide) baseStats_113_56 plateStats_113_56 (by decide +kernel)
theorem groupStats_321_113_56 : statsWU 321 113 56 = (877743, 164763326, 64155685, 36324925154) :=
  statsWU_of_cached (by decide) baseStats_113_56 plateStats_113_56 (by decide +kernel)
theorem groupStats_322_113_56 : statsWU 322 113 56 = (881049, 165827858, 64404186, 36667704458) :=
  statsWU_of_cached (by decide) baseStats_113_56 plateStats_113_56 (by decide +kernel)
theorem groupStats_338_113_56 : statsWU 338 113 56 = (933945, 183309986, 68380202, 42446671802) :=
  statsWU_of_cached (by decide) baseStats_113_56 plateStats_113_56 (by decide +kernel)
theorem groupStats_339_113_56 : statsWU 339 113 56 = (937251, 184430720, 68628703, 42826600628) :=
  statsWU_of_cached (by decide) baseStats_113_56 plateStats_113_56 (by decide +kernel)

def baseRank_113_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData171
def tailRank_113_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData71
theorem rank_eq_113_57 : buildWUTables 113 57 = (baseRank_113_57, tailRank_113_57) := by decide +kernel
private theorem baseStats_113_57 : tailBase 113 57 = (186789, 14826308, 12218976, 1273519688) := by decide +kernel
private theorem plateStats_113_57 : tailPlate 113 57 = (3306, 248501) := by decide +kernel
theorem groupStats_319_113_57 : statsWU 319 113 57 = (871131, 162644180, 63658683, 35645737208) :=
  statsWU_of_cached (by decide) baseStats_113_57 plateStats_113_57 (by decide +kernel)
theorem groupStats_320_113_57 : statsWU 320 113 57 = (874437, 163702100, 63907184, 35984271608) :=
  statsWU_of_cached (by decide) baseStats_113_57 plateStats_113_57 (by decide +kernel)
theorem groupStats_321_113_57 : statsWU 321 113 57 = (877743, 164763326, 64155685, 36324925154) :=
  statsWU_of_cached (by decide) baseStats_113_57 plateStats_113_57 (by decide +kernel)
theorem groupStats_322_113_57 : statsWU 322 113 57 = (881049, 165827858, 64404186, 36667704458) :=
  statsWU_of_cached (by decide) baseStats_113_57 plateStats_113_57 (by decide +kernel)
theorem groupStats_338_113_57 : statsWU 338 113 57 = (933945, 183309986, 68380202, 42446671802) :=
  statsWU_of_cached (by decide) baseStats_113_57 plateStats_113_57 (by decide +kernel)
theorem groupStats_339_113_57 : statsWU 339 113 57 = (937251, 184430720, 68628703, 42826600628) :=
  statsWU_of_cached (by decide) baseStats_113_57 plateStats_113_57 (by decide +kernel)

def baseRank_113_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData171
def tailRank_113_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData71
theorem rank_eq_113_58 : buildWUTables 113 58 = (baseRank_113_58, tailRank_113_58) := by decide +kernel
private theorem baseStats_113_58 : tailBase 113 58 = (186789, 14826308, 12218976, 1273519688) := by decide +kernel
private theorem plateStats_113_58 : tailPlate 113 58 = (3306, 248501) := by decide +kernel
theorem groupStats_319_113_58 : statsWU 319 113 58 = (871131, 162644180, 63658683, 35645737208) :=
  statsWU_of_cached (by decide) baseStats_113_58 plateStats_113_58 (by decide +kernel)
theorem groupStats_320_113_58 : statsWU 320 113 58 = (874437, 163702100, 63907184, 35984271608) :=
  statsWU_of_cached (by decide) baseStats_113_58 plateStats_113_58 (by decide +kernel)
theorem groupStats_321_113_58 : statsWU 321 113 58 = (877743, 164763326, 64155685, 36324925154) :=
  statsWU_of_cached (by decide) baseStats_113_58 plateStats_113_58 (by decide +kernel)
theorem groupStats_322_113_58 : statsWU 322 113 58 = (881049, 165827858, 64404186, 36667704458) :=
  statsWU_of_cached (by decide) baseStats_113_58 plateStats_113_58 (by decide +kernel)
theorem groupStats_338_113_58 : statsWU 338 113 58 = (933945, 183309986, 68380202, 42446671802) :=
  statsWU_of_cached (by decide) baseStats_113_58 plateStats_113_58 (by decide +kernel)
theorem groupStats_339_113_58 : statsWU 339 113 58 = (937251, 184430720, 68628703, 42826600628) :=
  statsWU_of_cached (by decide) baseStats_113_58 plateStats_113_58 (by decide +kernel)


end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

open BTree renaming node → n, leaf → l
private abbrev q2 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_114_55 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData172
def tailRank_114_55 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData69
theorem rank_eq_114_55 : buildWUTables 114 55 = (baseRank_114_55, tailRank_114_55) := by decide +kernel
private theorem baseStats_114_55 : tailBase 114 55 = (191520, 15336440, 12630100, 1329038200) := by decide +kernel
private theorem plateStats_114_55 : tailPlate 114 55 = (3360, 254660) := by decide +kernel
theorem groupStats_319_114_55 : statsWU 319 114 55 = (883680, 165189080, 65090060, 36219785560) :=
  statsWU_of_cached (by decide) baseStats_114_55 plateStats_114_55 (by decide +kernel)
theorem groupStats_320_114_55 : statsWU 320 114 55 = (887040, 166264280, 65344720, 36563849560) :=
  statsWU_of_cached (by decide) baseStats_114_55 plateStats_114_55 (by decide +kernel)
theorem groupStats_321_114_55 : statsWU 321 114 55 = (890400, 167342840, 65599380, 36910067320) :=
  statsWU_of_cached (by decide) baseStats_114_55 plateStats_114_55 (by decide +kernel)
theorem groupStats_335_114_55 : statsWU 335 114 55 = (937440, 182795480, 69164620, 41987023960) :=
  statsWU_of_cached (by decide) baseStats_114_55 plateStats_114_55 (by decide +kernel)
theorem groupStats_336_114_55 : statsWU 336 114 55 = (940800, 183924440, 69419280, 42366354520) :=
  statsWU_of_cached (by decide) baseStats_114_55 plateStats_114_55 (by decide +kernel)
theorem groupStats_351_114_55 : statsWU 351 114 55 = (991200, 201262040, 73239180, 48331429720) :=
  statsWU_of_cached (by decide) baseStats_114_55 plateStats_114_55 (by decide +kernel)

def baseRank_114_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData173
def tailRank_114_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData72
theorem rank_eq_114_56 : buildWUTables 114 56 = (baseRank_114_56, tailRank_114_56) := by decide +kernel
private theorem baseStats_114_56 : tailBase 114 56 = (191691, 15350974, 12649421, 1330319846) := by decide +kernel
private theorem plateStats_114_56 : tailPlate 114 56 = (3363, 254999) := by decide +kernel
theorem groupStats_319_114_56 : statsWU 319 114 56 = (884469, 165337411, 65179215, 36252219659) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_320_114_56 : statsWU 320 114 56 = (887832, 166413571, 65434214, 36596590859) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_334_114_56 : statsWU 334 114 56 = (934914, 181832926, 69004200, 41647194704) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_335_114_56 : statsWU 335 114 56 = (938277, 182959531, 69259199, 42024607379) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_336_114_56 : statsWU 336 114 56 = (941640, 184089499, 69514198, 42404276627) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_350_114_56 : statsWU 350 114 56 = (988722, 200262166, 73084184, 47960352824) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_351_114_56 : statsWU 351 114 56 = (992085, 201442579, 73339183, 48374677787) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)

def baseRank_114_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData174
def tailRank_114_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData77
theorem rank_eq_114_57 : buildWUTables 114 57 = (baseRank_114_57, tailRank_114_57) := by decide +kernel
private theorem baseStats_114_57 : tailBase 114 57 = (191748, 15355819, 12655919, 1330747099) := by decide +kernel
private theorem plateStats_114_57 : tailPlate 114 57 = (3364, 255113) := by decide +kernel
theorem groupStats_319_114_57 : statsWU 319 114 57 = (884732, 165386855, 65209197, 36263031063) :=
  statsWU_of_cached (by decide) baseStats_114_57 plateStats_114_57 (by decide +kernel)
theorem groupStats_334_114_57 : statsWU 334 114 57 = (935192, 181887275, 69035892, 41659610323) :=
  statsWU_of_cached (by decide) baseStats_114_57 plateStats_114_57 (by decide +kernel)
theorem groupStats_335_114_57 : statsWU 335 114 57 = (938556, 183014215, 69291005, 42037135223) :=
  statsWU_of_cached (by decide) baseStats_114_57 plateStats_114_57 (by decide +kernel)
theorem groupStats_336_114_57 : statsWU 336 114 57 = (941920, 184144519, 69546118, 42416917367) :=
  statsWU_of_cached (by decide) baseStats_114_57 plateStats_114_57 (by decide +kernel)
theorem groupStats_351_114_57 : statsWU 351 114 57 = (992380, 201502759, 73372813, 48389093847) :=
  statsWU_of_cached (by decide) baseStats_114_57 plateStats_114_57 (by decide +kernel)


end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

open BTree renaming node → n, leaf → l
private abbrev q3 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_114_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData174
def tailRank_114_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData77
theorem rank_eq_114_58 : buildWUTables 114 58 = (baseRank_114_58, tailRank_114_58) := by decide +kernel
private theorem baseStats_114_58 : tailBase 114 58 = (191748, 15355819, 12655919, 1330747099) := by decide +kernel
private theorem plateStats_114_58 : tailPlate 114 58 = (3364, 255113) := by decide +kernel
theorem groupStats_319_114_58 : statsWU 319 114 58 = (884732, 165386855, 65209197, 36263031063) :=
  statsWU_of_cached (by decide) baseStats_114_58 plateStats_114_58 (by decide +kernel)
theorem groupStats_325_114_58 : statsWU 325 114 58 = (904916, 171896195, 66739875, 38362352083) :=
  statsWU_of_cached (by decide) baseStats_114_58 plateStats_114_58 (by decide +kernel)
theorem groupStats_334_114_58 : statsWU 334 114 58 = (935192, 181887275, 69035892, 41659610323) :=
  statsWU_of_cached (by decide) baseStats_114_58 plateStats_114_58 (by decide +kernel)
theorem groupStats_335_114_58 : statsWU 335 114 58 = (938556, 183014215, 69291005, 42037135223) :=
  statsWU_of_cached (by decide) baseStats_114_58 plateStats_114_58 (by decide +kernel)
theorem groupStats_336_114_58 : statsWU 336 114 58 = (941920, 184144519, 69546118, 42416917367) :=
  statsWU_of_cached (by decide) baseStats_114_58 plateStats_114_58 (by decide +kernel)
theorem groupStats_339_114_58 : statsWU 339 114 58 = (952012, 187555615, 70311457, 43569874543) :=
  statsWU_of_cached (by decide) baseStats_114_58 plateStats_114_58 (by decide +kernel)
theorem groupStats_351_114_58 : statsWU 351 114 58 = (992380, 201502759, 73372813, 48389093847) :=
  statsWU_of_cached (by decide) baseStats_114_58 plateStats_114_58 (by decide +kernel)

def baseRank_115_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData175
def tailRank_115_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData73
theorem rank_eq_115_56 : buildWUTables 115 56 = (baseRank_115_56, tailRank_115_56) := by decide +kernel
private theorem baseStats_115_56 : tailBase 115 56 = (196650, 15887040, 13087960, 1388915010) := by decide +kernel
private theorem plateStats_115_56 : tailPlate 115 56 = (3420, 261554) := by decide +kernel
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
theorem groupStats_347_115_56 : statsWU 347 115 56 = (993510, 199961700, 74030042, 47515156110) :=
  statsWU_of_cached (by decide) baseStats_115_56 plateStats_115_56 (by decide +kernel)
theorem groupStats_353_115_56 : statsWU 353 115 56 = (1014030, 207153960, 75599366, 50036103090) :=
  statsWU_of_cached (by decide) baseStats_115_56 plateStats_115_56 (by decide +kernel)
theorem groupStats_354_115_56 : statsWU 354 115 56 = (1017450, 208364640, 75860920, 50464683810) :=
  statsWU_of_cached (by decide) baseStats_115_56 plateStats_115_56 (by decide +kernel)
theorem groupStats_355_115_56 : statsWU 355 115 56 = (1020870, 209578740, 76122474, 50895689310) :=
  statsWU_of_cached (by decide) baseStats_115_56 plateStats_115_56 (by decide +kernel)
theorem groupStats_356_115_56 : statsWU 356 115 56 = (1024290, 210796260, 76384028, 51329126430) :=
  statsWU_of_cached (by decide) baseStats_115_56 plateStats_115_56 (by decide +kernel)
theorem groupStats_357_115_56 : statsWU 357 115 56 = (1027710, 212017200, 76645582, 51765002010) :=
  statsWU_of_cached (by decide) baseStats_115_56 plateStats_115_56 (by decide +kernel)
theorem groupStats_358_115_56 : statsWU 358 115 56 = (1031130, 213241560, 76907136, 52203322890) :=
  statsWU_of_cached (by decide) baseStats_115_56 plateStats_115_56 (by decide +kernel)
theorem groupStats_359_115_56 : statsWU 359 115 56 = (1034550, 214469340, 77168690, 52644095910) :=
  statsWU_of_cached (by decide) baseStats_115_56 plateStats_115_56 (by decide +kernel)
theorem groupStats_360_115_56 : statsWU 360 115 56 = (1037970, 215700540, 77430244, 53087327910) :=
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
theorem groupStats_347_115_57 : statsWU 347 115 57 = (994091, 200079207, 74096566, 47543007769) :=
  statsWU_of_cached (by decide) baseStats_115_57 plateStats_115_57 (by decide +kernel)
theorem groupStats_353_115_57 : statsWU 353 115 57 = (1014623, 207275673, 75667264, 50065428987) :=
  statsWU_of_cached (by decide) baseStats_115_57 plateStats_115_57 (by decide +kernel)
theorem groupStats_354_115_57 : statsWU 354 115 57 = (1018045, 208487061, 75929047, 50494260339) :=
  statsWU_of_cached (by decide) baseStats_115_57 plateStats_115_57 (by decide +kernel)
theorem groupStats_355_115_57 : statsWU 355 115 57 = (1021467, 209701871, 76190830, 50925517889) :=
  statsWU_of_cached (by decide) baseStats_115_57 plateStats_115_57 (by decide +kernel)
theorem groupStats_356_115_57 : statsWU 356 115 57 = (1024889, 210920103, 76452613, 51359208481) :=
  statsWU_of_cached (by decide) baseStats_115_57 plateStats_115_57 (by decide +kernel)
theorem groupStats_357_115_57 : statsWU 357 115 57 = (1028311, 212141757, 76714396, 51795338959) :=
  statsWU_of_cached (by decide) baseStats_115_57 plateStats_115_57 (by decide +kernel)
theorem groupStats_358_115_57 : statsWU 358 115 57 = (1031733, 213366833, 76976179, 52233916167) :=
  statsWU_of_cached (by decide) baseStats_115_57 plateStats_115_57 (by decide +kernel)
theorem groupStats_359_115_57 : statsWU 359 115 57 = (1035155, 214595331, 77237962, 52674946949) :=
  statsWU_of_cached (by decide) baseStats_115_57 plateStats_115_57 (by decide +kernel)
theorem groupStats_360_115_57 : statsWU 360 115 57 = (1038577, 215827251, 77499745, 53118438149) :=
  statsWU_of_cached (by decide) baseStats_115_57 plateStats_115_57 (by decide +kernel)


end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece3

section BundlePiece4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

open BTree renaming node → n, leaf → l
private abbrev q4 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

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
theorem groupStats_347_115_58 : statsWU 347 115 58 = (994091, 200079207, 74096566, 47543007769) :=
  statsWU_of_cached (by decide) baseStats_115_58 plateStats_115_58 (by decide +kernel)
theorem groupStats_353_115_58 : statsWU 353 115 58 = (1014623, 207275673, 75667264, 50065428987) :=
  statsWU_of_cached (by decide) baseStats_115_58 plateStats_115_58 (by decide +kernel)
theorem groupStats_354_115_58 : statsWU 354 115 58 = (1018045, 208487061, 75929047, 50494260339) :=
  statsWU_of_cached (by decide) baseStats_115_58 plateStats_115_58 (by decide +kernel)
theorem groupStats_355_115_58 : statsWU 355 115 58 = (1021467, 209701871, 76190830, 50925517889) :=
  statsWU_of_cached (by decide) baseStats_115_58 plateStats_115_58 (by decide +kernel)
theorem groupStats_356_115_58 : statsWU 356 115 58 = (1024889, 210920103, 76452613, 51359208481) :=
  statsWU_of_cached (by decide) baseStats_115_58 plateStats_115_58 (by decide +kernel)
theorem groupStats_357_115_58 : statsWU 357 115 58 = (1028311, 212141757, 76714396, 51795338959) :=
  statsWU_of_cached (by decide) baseStats_115_58 plateStats_115_58 (by decide +kernel)
theorem groupStats_358_115_58 : statsWU 358 115 58 = (1031733, 213366833, 76976179, 52233916167) :=
  statsWU_of_cached (by decide) baseStats_115_58 plateStats_115_58 (by decide +kernel)
theorem groupStats_359_115_58 : statsWU 359 115 58 = (1035155, 214595331, 77237962, 52674946949) :=
  statsWU_of_cached (by decide) baseStats_115_58 plateStats_115_58 (by decide +kernel)
theorem groupStats_360_115_58 : statsWU 360 115 58 = (1038577, 215827251, 77499745, 53118438149) :=
  statsWU_of_cached (by decide) baseStats_115_58 plateStats_115_58 (by decide +kernel)

def baseRank_115_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData176
def tailRank_115_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData78
theorem rank_eq_115_59 : buildWUTables 115 59 = (baseRank_115_59, tailRank_115_59) := by decide +kernel
private theorem baseStats_115_59 : tailBase 115 59 = (196765, 15896901, 13101127, 1389792259) := by decide +kernel
private theorem plateStats_115_59 : tailPlate 115 59 = (3422, 261783) := by decide +kernel
theorem groupStats_353_115_59 : statsWU 353 115 59 = (1014623, 207275673, 75667264, 50065428987) :=
  statsWU_of_cached (by decide) baseStats_115_59 plateStats_115_59 (by decide +kernel)
theorem groupStats_354_115_59 : statsWU 354 115 59 = (1018045, 208487061, 75929047, 50494260339) :=
  statsWU_of_cached (by decide) baseStats_115_59 plateStats_115_59 (by decide +kernel)
theorem groupStats_355_115_59 : statsWU 355 115 59 = (1021467, 209701871, 76190830, 50925517889) :=
  statsWU_of_cached (by decide) baseStats_115_59 plateStats_115_59 (by decide +kernel)
theorem groupStats_356_115_59 : statsWU 356 115 59 = (1024889, 210920103, 76452613, 51359208481) :=
  statsWU_of_cached (by decide) baseStats_115_59 plateStats_115_59 (by decide +kernel)
theorem groupStats_357_115_59 : statsWU 357 115 59 = (1028311, 212141757, 76714396, 51795338959) :=
  statsWU_of_cached (by decide) baseStats_115_59 plateStats_115_59 (by decide +kernel)
theorem groupStats_358_115_59 : statsWU 358 115 59 = (1031733, 213366833, 76976179, 52233916167) :=
  statsWU_of_cached (by decide) baseStats_115_59 plateStats_115_59 (by decide +kernel)
theorem groupStats_359_115_59 : statsWU 359 115 59 = (1035155, 214595331, 77237962, 52674946949) :=
  statsWU_of_cached (by decide) baseStats_115_59 plateStats_115_59 (by decide +kernel)
theorem groupStats_360_115_59 : statsWU 360 115 59 = (1038577, 215827251, 77499745, 53118438149) :=
  statsWU_of_cached (by decide) baseStats_115_59 plateStats_115_59 (by decide +kernel)

def baseRank_115_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData176
def tailRank_115_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData78
theorem rank_eq_115_60 : buildWUTables 115 60 = (baseRank_115_60, tailRank_115_60) := by decide +kernel
private theorem baseStats_115_60 : tailBase 115 60 = (196765, 15896901, 13101127, 1389792259) := by decide +kernel
private theorem plateStats_115_60 : tailPlate 115 60 = (3422, 261783) := by decide +kernel
theorem groupStats_353_115_60 : statsWU 353 115 60 = (1014623, 207275673, 75667264, 50065428987) :=
  statsWU_of_cached (by decide) baseStats_115_60 plateStats_115_60 (by decide +kernel)
theorem groupStats_354_115_60 : statsWU 354 115 60 = (1018045, 208487061, 75929047, 50494260339) :=
  statsWU_of_cached (by decide) baseStats_115_60 plateStats_115_60 (by decide +kernel)
theorem groupStats_355_115_60 : statsWU 355 115 60 = (1021467, 209701871, 76190830, 50925517889) :=
  statsWU_of_cached (by decide) baseStats_115_60 plateStats_115_60 (by decide +kernel)
theorem groupStats_356_115_60 : statsWU 356 115 60 = (1024889, 210920103, 76452613, 51359208481) :=
  statsWU_of_cached (by decide) baseStats_115_60 plateStats_115_60 (by decide +kernel)
theorem groupStats_357_115_60 : statsWU 357 115 60 = (1028311, 212141757, 76714396, 51795338959) :=
  statsWU_of_cached (by decide) baseStats_115_60 plateStats_115_60 (by decide +kernel)
theorem groupStats_358_115_60 : statsWU 358 115 60 = (1031733, 213366833, 76976179, 52233916167) :=
  statsWU_of_cached (by decide) baseStats_115_60 plateStats_115_60 (by decide +kernel)
theorem groupStats_359_115_60 : statsWU 359 115 60 = (1035155, 214595331, 77237962, 52674946949) :=
  statsWU_of_cached (by decide) baseStats_115_60 plateStats_115_60 (by decide +kernel)
theorem groupStats_360_115_60 : statsWU 360 115 60 = (1038577, 215827251, 77499745, 53118438149) :=
  statsWU_of_cached (by decide) baseStats_115_60 plateStats_115_60 (by decide +kernel)


end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece4

section BundlePiece5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

open BTree renaming node → n, leaf → l
private abbrev q5 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_115_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData176
def tailRank_115_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData78
theorem rank_eq_115_61 : buildWUTables 115 61 = (baseRank_115_61, tailRank_115_61) := by decide +kernel
private theorem baseStats_115_61 : tailBase 115 61 = (196765, 15896901, 13101127, 1389792259) := by decide +kernel
private theorem plateStats_115_61 : tailPlate 115 61 = (3422, 261783) := by decide +kernel
theorem groupStats_353_115_61 : statsWU 353 115 61 = (1014623, 207275673, 75667264, 50065428987) :=
  statsWU_of_cached (by decide) baseStats_115_61 plateStats_115_61 (by decide +kernel)
theorem groupStats_354_115_61 : statsWU 354 115 61 = (1018045, 208487061, 75929047, 50494260339) :=
  statsWU_of_cached (by decide) baseStats_115_61 plateStats_115_61 (by decide +kernel)
theorem groupStats_355_115_61 : statsWU 355 115 61 = (1021467, 209701871, 76190830, 50925517889) :=
  statsWU_of_cached (by decide) baseStats_115_61 plateStats_115_61 (by decide +kernel)
theorem groupStats_356_115_61 : statsWU 356 115 61 = (1024889, 210920103, 76452613, 51359208481) :=
  statsWU_of_cached (by decide) baseStats_115_61 plateStats_115_61 (by decide +kernel)
theorem groupStats_357_115_61 : statsWU 357 115 61 = (1028311, 212141757, 76714396, 51795338959) :=
  statsWU_of_cached (by decide) baseStats_115_61 plateStats_115_61 (by decide +kernel)
theorem groupStats_358_115_61 : statsWU 358 115 61 = (1031733, 213366833, 76976179, 52233916167) :=
  statsWU_of_cached (by decide) baseStats_115_61 plateStats_115_61 (by decide +kernel)
theorem groupStats_359_115_61 : statsWU 359 115 61 = (1035155, 214595331, 77237962, 52674946949) :=
  statsWU_of_cached (by decide) baseStats_115_61 plateStats_115_61 (by decide +kernel)
theorem groupStats_360_115_61 : statsWU 360 115 61 = (1038577, 215827251, 77499745, 53118438149) :=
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
theorem groupStats_348_116_56 : statsWU 348 116 56 = (1011807, 204387332, 76017328, 48719448158) :=
  statsWU_of_cached (by decide) baseStats_116_56 plateStats_116_56 (by decide +kernel)
theorem groupStats_349_116_56 : statsWU 349 116 56 = (1015284, 205600805, 76285494, 49142950235) :=
  statsWU_of_cached (by decide) baseStats_116_56 plateStats_116_56 (by decide +kernel)
theorem groupStats_350_116_56 : statsWU 350 116 56 = (1018761, 206817755, 76553660, 49568882735) :=
  statsWU_of_cached (by decide) baseStats_116_56 plateStats_116_56 (by decide +kernel)
theorem groupStats_351_116_56 : statsWU 351 116 56 = (1022238, 208038182, 76821826, 49997252612) :=
  statsWU_of_cached (by decide) baseStats_116_56 plateStats_116_56 (by decide +kernel)
theorem groupStats_352_116_56 : statsWU 352 116 56 = (1025715, 209262086, 77089992, 50428066820) :=
  statsWU_of_cached (by decide) baseStats_116_56 plateStats_116_56 (by decide +kernel)
theorem groupStats_353_116_56 : statsWU 353 116 56 = (1029192, 210489467, 77358158, 50861332313) :=
  statsWU_of_cached (by decide) baseStats_116_56 plateStats_116_56 (by decide +kernel)
theorem groupStats_354_116_56 : statsWU 354 116 56 = (1032669, 211720325, 77626324, 51297056045) :=
  statsWU_of_cached (by decide) baseStats_116_56 plateStats_116_56 (by decide +kernel)
theorem groupStats_374_116_56 : statsWU 374 116 56 = (1102209, 237067655, 82989644, 60538470035) :=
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
theorem groupStats_344_116_57 : statsWU 344 116 57 = (998760, 199741270, 75043677, 47090300050) :=
  statsWU_of_cached (by decide) baseStats_116_57 plateStats_116_57 (by decide +kernel)
theorem groupStats_347_116_57 : statsWU 347 116 57 = (1009200, 203353510, 75849210, 48340142050) :=
  statsWU_of_cached (by decide) baseStats_116_57 plateStats_116_57 (by decide +kernel)
theorem groupStats_348_116_57 : statsWU 348 116 57 = (1012680, 204564550, 76117721, 48761583970) :=
  statsWU_of_cached (by decide) baseStats_116_57 plateStats_116_57 (by decide +kernel)
theorem groupStats_349_116_57 : statsWU 349 116 57 = (1016160, 205779070, 76386232, 49185451450) :=
  statsWU_of_cached (by decide) baseStats_116_57 plateStats_116_57 (by decide +kernel)
theorem groupStats_350_116_57 : statsWU 350 116 57 = (1019640, 206997070, 76654743, 49611751450) :=
  statsWU_of_cached (by decide) baseStats_116_57 plateStats_116_57 (by decide +kernel)
theorem groupStats_351_116_57 : statsWU 351 116 57 = (1023120, 208218550, 76923254, 50040490930) :=
  statsWU_of_cached (by decide) baseStats_116_57 plateStats_116_57 (by decide +kernel)
theorem groupStats_352_116_57 : statsWU 352 116 57 = (1026600, 209443510, 77191765, 50471676850) :=
  statsWU_of_cached (by decide) baseStats_116_57 plateStats_116_57 (by decide +kernel)
theorem groupStats_353_116_57 : statsWU 353 116 57 = (1030080, 210671950, 77460276, 50905316170) :=
  statsWU_of_cached (by decide) baseStats_116_57 plateStats_116_57 (by decide +kernel)
theorem groupStats_373_116_57 : statsWU 373 116 57 = (1099680, 235971550, 82830496, 60104034970) :=
  statsWU_of_cached (by decide) baseStats_116_57 plateStats_116_57 (by decide +kernel)
theorem groupStats_374_116_57 : statsWU 374 116 57 = (1103160, 237273070, 83099007, 60590803450) :=
  statsWU_of_cached (by decide) baseStats_116_57 plateStats_116_57 (by decide +kernel)


end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece5

section BundlePiece6

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

open BTree renaming node → n, leaf → l
private abbrev q6 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_116_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData179
def tailRank_116_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData83
theorem rank_eq_116_58 : buildWUTables 116 58 = (baseRank_116_58, tailRank_116_58) := by decide +kernel
private theorem baseStats_116_58 : tailBase 116 58 = (201898, 16454687, 13561386, 1451141875) := by decide +kernel
private theorem plateStats_116_58 : tailPlate 116 58 = (3481, 268627) := by decide +kernel
theorem groupStats_338_116_58 : statsWU 338 116 58 = (978161, 192666388, 73465207, 44668031874) :=
  statsWU_of_cached (by decide) baseStats_116_58 plateStats_116_58 (by decide +kernel)
theorem groupStats_343_116_58 : statsWU 343 116 58 = (995566, 198601493, 74808342, 46691937489) :=
  statsWU_of_cached (by decide) baseStats_116_58 plateStats_116_58 (by decide +kernel)
theorem groupStats_347_116_58 : statsWU 347 116 58 = (1009490, 203412235, 75882850, 48354066255) :=
  statsWU_of_cached (by decide) baseStats_116_58 plateStats_116_58 (by decide +kernel)
theorem groupStats_348_116_58 : statsWU 348 116 58 = (1012971, 204623623, 76151477, 48775629279) :=
  statsWU_of_cached (by decide) baseStats_116_58 plateStats_116_58 (by decide +kernel)
theorem groupStats_349_116_58 : statsWU 349 116 58 = (1016452, 205838492, 76420104, 49199618560) :=
  statsWU_of_cached (by decide) baseStats_116_58 plateStats_116_58 (by decide +kernel)
theorem groupStats_350_116_58 : statsWU 350 116 58 = (1019933, 207056842, 76688731, 49626041060) :=
  statsWU_of_cached (by decide) baseStats_116_58 plateStats_116_58 (by decide +kernel)
theorem groupStats_351_116_58 : statsWU 351 116 58 = (1023414, 208278673, 76957358, 50054903741) :=
  statsWU_of_cached (by decide) baseStats_116_58 plateStats_116_58 (by decide +kernel)
theorem groupStats_352_116_58 : statsWU 352 116 58 = (1026895, 209503985, 77225985, 50486213565) :=
  statsWU_of_cached (by decide) baseStats_116_58 plateStats_116_58 (by decide +kernel)
theorem groupStats_353_116_58 : statsWU 353 116 58 = (1030376, 210732778, 77494612, 50919977494) :=
  statsWU_of_cached (by decide) baseStats_116_58 plateStats_116_58 (by decide +kernel)
theorem groupStats_372_116_58 : statsWU 372 116 58 = (1096515, 234741235, 82598525, 59637031555) :=
  statsWU_of_cached (by decide) baseStats_116_58 plateStats_116_58 (by decide +kernel)
theorem groupStats_373_116_58 : statsWU 373 116 58 = (1099996, 236039648, 82867152, 60121339604) :=
  statsWU_of_cached (by decide) baseStats_116_58 plateStats_116_58 (by decide +kernel)
theorem groupStats_374_116_58 : statsWU 374 116 58 = (1103477, 237341542, 83135779, 60608247960) :=
  statsWU_of_cached (by decide) baseStats_116_58 plateStats_116_58 (by decide +kernel)

def baseRank_116_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData179
def tailRank_116_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData83
theorem rank_eq_116_59 : buildWUTables 116 59 = (baseRank_116_59, tailRank_116_59) := by decide +kernel
private theorem baseStats_116_59 : tailBase 116 59 = (201898, 16454687, 13561386, 1451141875) := by decide +kernel
private theorem plateStats_116_59 : tailPlate 116 59 = (3481, 268627) := by decide +kernel
theorem groupStats_348_116_59 : statsWU 348 116 59 = (1012971, 204623623, 76151477, 48775629279) :=
  statsWU_of_cached (by decide) baseStats_116_59 plateStats_116_59 (by decide +kernel)
theorem groupStats_349_116_59 : statsWU 349 116 59 = (1016452, 205838492, 76420104, 49199618560) :=
  statsWU_of_cached (by decide) baseStats_116_59 plateStats_116_59 (by decide +kernel)
theorem groupStats_350_116_59 : statsWU 350 116 59 = (1019933, 207056842, 76688731, 49626041060) :=
  statsWU_of_cached (by decide) baseStats_116_59 plateStats_116_59 (by decide +kernel)
theorem groupStats_351_116_59 : statsWU 351 116 59 = (1023414, 208278673, 76957358, 50054903741) :=
  statsWU_of_cached (by decide) baseStats_116_59 plateStats_116_59 (by decide +kernel)
theorem groupStats_352_116_59 : statsWU 352 116 59 = (1026895, 209503985, 77225985, 50486213565) :=
  statsWU_of_cached (by decide) baseStats_116_59 plateStats_116_59 (by decide +kernel)
theorem groupStats_353_116_59 : statsWU 353 116 59 = (1030376, 210732778, 77494612, 50919977494) :=
  statsWU_of_cached (by decide) baseStats_116_59 plateStats_116_59 (by decide +kernel)
theorem groupStats_372_116_59 : statsWU 372 116 59 = (1096515, 234741235, 82598525, 59637031555) :=
  statsWU_of_cached (by decide) baseStats_116_59 plateStats_116_59 (by decide +kernel)
theorem groupStats_373_116_59 : statsWU 373 116 59 = (1099996, 236039648, 82867152, 60121339604) :=
  statsWU_of_cached (by decide) baseStats_116_59 plateStats_116_59 (by decide +kernel)
theorem groupStats_374_116_59 : statsWU 374 116 59 = (1103477, 237341542, 83135779, 60608247960) :=
  statsWU_of_cached (by decide) baseStats_116_59 plateStats_116_59 (by decide +kernel)

def baseRank_116_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData179
def tailRank_116_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData83
theorem rank_eq_116_60 : buildWUTables 116 60 = (baseRank_116_60, tailRank_116_60) := by decide +kernel
private theorem baseStats_116_60 : tailBase 116 60 = (201898, 16454687, 13561386, 1451141875) := by decide +kernel
private theorem plateStats_116_60 : tailPlate 116 60 = (3481, 268627) := by decide +kernel
theorem groupStats_348_116_60 : statsWU 348 116 60 = (1012971, 204623623, 76151477, 48775629279) :=
  statsWU_of_cached (by decide) baseStats_116_60 plateStats_116_60 (by decide +kernel)
theorem groupStats_349_116_60 : statsWU 349 116 60 = (1016452, 205838492, 76420104, 49199618560) :=
  statsWU_of_cached (by decide) baseStats_116_60 plateStats_116_60 (by decide +kernel)
theorem groupStats_350_116_60 : statsWU 350 116 60 = (1019933, 207056842, 76688731, 49626041060) :=
  statsWU_of_cached (by decide) baseStats_116_60 plateStats_116_60 (by decide +kernel)
theorem groupStats_351_116_60 : statsWU 351 116 60 = (1023414, 208278673, 76957358, 50054903741) :=
  statsWU_of_cached (by decide) baseStats_116_60 plateStats_116_60 (by decide +kernel)
theorem groupStats_352_116_60 : statsWU 352 116 60 = (1026895, 209503985, 77225985, 50486213565) :=
  statsWU_of_cached (by decide) baseStats_116_60 plateStats_116_60 (by decide +kernel)
theorem groupStats_353_116_60 : statsWU 353 116 60 = (1030376, 210732778, 77494612, 50919977494) :=
  statsWU_of_cached (by decide) baseStats_116_60 plateStats_116_60 (by decide +kernel)
theorem groupStats_372_116_60 : statsWU 372 116 60 = (1096515, 234741235, 82598525, 59637031555) :=
  statsWU_of_cached (by decide) baseStats_116_60 plateStats_116_60 (by decide +kernel)
theorem groupStats_373_116_60 : statsWU 373 116 60 = (1099996, 236039648, 82867152, 60121339604) :=
  statsWU_of_cached (by decide) baseStats_116_60 plateStats_116_60 (by decide +kernel)
theorem groupStats_374_116_60 : statsWU 374 116 60 = (1103477, 237341542, 83135779, 60608247960) :=
  statsWU_of_cached (by decide) baseStats_116_60 plateStats_116_60 (by decide +kernel)


end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece6

section BundlePiece7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

open BTree renaming node → n, leaf → l
private abbrev q7 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_116_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData179
def tailRank_116_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData83
theorem rank_eq_116_61 : buildWUTables 116 61 = (baseRank_116_61, tailRank_116_61) := by decide +kernel
private theorem baseStats_116_61 : tailBase 116 61 = (201898, 16454687, 13561386, 1451141875) := by decide +kernel
private theorem plateStats_116_61 : tailPlate 116 61 = (3481, 268627) := by decide +kernel
theorem groupStats_348_116_61 : statsWU 348 116 61 = (1012971, 204623623, 76151477, 48775629279) :=
  statsWU_of_cached (by decide) baseStats_116_61 plateStats_116_61 (by decide +kernel)
theorem groupStats_349_116_61 : statsWU 349 116 61 = (1016452, 205838492, 76420104, 49199618560) :=
  statsWU_of_cached (by decide) baseStats_116_61 plateStats_116_61 (by decide +kernel)
theorem groupStats_350_116_61 : statsWU 350 116 61 = (1019933, 207056842, 76688731, 49626041060) :=
  statsWU_of_cached (by decide) baseStats_116_61 plateStats_116_61 (by decide +kernel)
theorem groupStats_351_116_61 : statsWU 351 116 61 = (1023414, 208278673, 76957358, 50054903741) :=
  statsWU_of_cached (by decide) baseStats_116_61 plateStats_116_61 (by decide +kernel)
theorem groupStats_352_116_61 : statsWU 352 116 61 = (1026895, 209503985, 77225985, 50486213565) :=
  statsWU_of_cached (by decide) baseStats_116_61 plateStats_116_61 (by decide +kernel)
theorem groupStats_353_116_61 : statsWU 353 116 61 = (1030376, 210732778, 77494612, 50919977494) :=
  statsWU_of_cached (by decide) baseStats_116_61 plateStats_116_61 (by decide +kernel)
theorem groupStats_372_116_61 : statsWU 372 116 61 = (1096515, 234741235, 82598525, 59637031555) :=
  statsWU_of_cached (by decide) baseStats_116_61 plateStats_116_61 (by decide +kernel)
theorem groupStats_373_116_61 : statsWU 373 116 61 = (1099996, 236039648, 82867152, 60121339604) :=
  statsWU_of_cached (by decide) baseStats_116_61 plateStats_116_61 (by decide +kernel)

def baseRank_117_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData181
def tailRank_117_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData80
theorem rank_eq_117_57 : buildWUTables 117 57 = (baseRank_117_57, tailRank_117_57) := by decide +kernel
private theorem baseStats_117_57 : tailBase 117 57 = (206973, 17014242, 14016570, 1513482102) := by decide +kernel
private theorem plateStats_117_57 : tailPlate 117 57 = (3538, 275297) := by decide +kernel
theorem groupStats_340_117_57 : statsWU 340 117 57 = (999485, 198103234, 75683098, 46206007574) :=
  statsWU_of_cached (by decide) baseStats_117_57 plateStats_117_57 (by decide +kernel)
theorem groupStats_343_117_57 : statsWU 343 117 57 = (1010099, 201733222, 76508989, 47447470546) :=
  statsWU_of_cached (by decide) baseStats_117_57 plateStats_117_57 (by decide +kernel)
theorem groupStats_346_117_57 : statsWU 346 117 57 = (1020713, 205395052, 77334880, 48710808972) :=
  statsWU_of_cached (by decide) baseStats_117_57 plateStats_117_57 (by decide +kernel)
theorem groupStats_347_117_57 : statsWU 347 117 57 = (1024251, 206622738, 77610177, 49136816014) :=
  statsWU_of_cached (by decide) baseStats_117_57 plateStats_117_57 (by decide +kernel)
theorem groupStats_348_117_57 : statsWU 348 117 57 = (1027789, 207853962, 77885474, 49565281966) :=
  statsWU_of_cached (by decide) baseStats_117_57 plateStats_117_57 (by decide +kernel)
theorem groupStats_349_117_57 : statsWU 349 117 57 = (1031327, 209088724, 78160771, 49996213904) :=
  statsWU_of_cached (by decide) baseStats_117_57 plateStats_117_57 (by decide +kernel)
theorem groupStats_366_117_57 : statsWU 366 117 57 = (1091473, 230620992, 82840820, 57706209352) :=
  statsWU_of_cached (by decide) baseStats_117_57 plateStats_117_57 (by decide +kernel)
theorem groupStats_367_117_57 : statsWU 367 117 57 = (1095011, 231919438, 83116117, 58182739034) :=
  statsWU_of_cached (by decide) baseStats_117_57 plateStats_117_57 (by decide +kernel)
theorem groupStats_368_117_57 : statsWU 368 117 57 = (1098549, 233221422, 83391414, 58661869146) :=
  statsWU_of_cached (by decide) baseStats_117_57 plateStats_117_57 (by decide +kernel)
theorem groupStats_369_117_57 : statsWU 369 117 57 = (1102087, 234526944, 83666711, 59143606764) :=
  statsWU_of_cached (by decide) baseStats_117_57 plateStats_117_57 (by decide +kernel)
theorem groupStats_377_117_57 : statsWU 377 117 57 = (1130391, 245098488, 85869087, 63092227044) :=
  statsWU_of_cached (by decide) baseStats_117_57 plateStats_117_57 (by decide +kernel)
theorem groupStats_378_117_57 : statsWU 378 117 57 = (1133929, 246435852, 86144384, 63597750636) :=
  statsWU_of_cached (by decide) baseStats_117_57 plateStats_117_57 (by decide +kernel)

def baseRank_117_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData182
def tailRank_117_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData84
theorem rank_eq_117_58 : buildWUTables 117 58 = (baseRank_117_58, tailRank_117_58) := by decide +kernel
private theorem baseStats_117_58 : tailBase 117 58 = (207090, 17024450, 14030200, 1514406100) := by decide +kernel
private theorem plateStats_117_58 : tailPlate 117 58 = (3540, 275530) := by decide +kernel
theorem groupStats_343_117_58 : statsWU 343 117 58 = (1010670, 201847850, 76575510, 47474360620) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)
theorem groupStats_344_117_58 : statsWU 344 117 58 = (1014210, 203065610, 76851040, 47893270060) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)
theorem groupStats_346_117_58 : statsWU 346 117 58 = (1021290, 205511750, 77402100, 48738413200) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)
theorem groupStats_347_117_58 : statsWU 347 117 58 = (1024830, 206740130, 77677630, 49164661060) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)
theorem groupStats_348_117_58 : statsWU 348 117 58 = (1028370, 207972050, 77953160, 49593369220) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)
theorem groupStats_365_117_58 : statsWU 365 117 58 = (1088550, 229456310, 82637170, 57264694360) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)
theorem groupStats_366_117_58 : statsWU 366 117 58 = (1092090, 230751950, 82912700, 57738898600) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)
theorem groupStats_367_117_58 : statsWU 367 117 58 = (1095630, 232051130, 83188230, 58215697660) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)
theorem groupStats_368_117_58 : statsWU 368 117 58 = (1099170, 233353850, 83463760, 58695098620) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)
theorem groupStats_369_117_58 : statsWU 369 117 58 = (1102710, 234660110, 83739290, 59177108560) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)
theorem groupStats_377_117_58 : statsWU 377 117 58 = (1131030, 245237630, 85943530, 63127960960) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)


end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece7
