import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularCacheBundle008
import ProximityPrize.SubmissionLower.AnchorStatsTail7034
import ProximityPrize.SubmissionLower.PackedRankData7040Part003
import ProximityPrize.SubmissionLower.PackedRankData7040Part001

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateHighRegular7040

open BTree renaming node → n, leaf → l
private abbrev q0 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_112_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData169
def tailRank_112_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData70
theorem rank_eq_112_57 : buildWUTables 112 57 = (baseRank_112_57, tailRank_112_57) := by decide +kernel
private theorem baseStats_112_57 : tailBase 112 57 = (181944, 14312928, 11796568, 1218478968) := by decide +kernel
private theorem plateStats_112_57 : tailPlate 112 57 = (3249, 242060) := by decide +kernel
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
theorem groupStats_340_112_57 : statsWU 340 112 57 = (925965, 182461674, 67228308, 42471467334) :=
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
theorem groupStats_340_112_58 : statsWU 340 112 58 = (925965, 182461674, 67228308, 42471467334) :=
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
theorem groupStats_316_113_55 : statsWU 316 113 55 = (860692, 159393220, 62854568, 34621763568) :=
  statsWU_of_cached (by decide) baseStats_113_55 plateStats_113_55 (by decide +kernel)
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
theorem groupStats_337_113_55 : statsWU 337 113 55 = (930076, 182081788, 68068364, 42043469384) :=
  statsWU_of_cached (by decide) baseStats_113_55 plateStats_113_55 (by decide +kernel)
theorem groupStats_338_113_55 : statsWU 338 113 55 = (933380, 183198540, 68316640, 42420931560) :=
  statsWU_of_cached (by decide) baseStats_113_55 plateStats_113_55 (by decide +kernel)
theorem groupStats_347_113_55 : statsWU 347 113 55 = (963116, 193397988, 70551124, 45919540464) :=
  statsWU_of_cached (by decide) baseStats_113_55 plateStats_113_55 (by decide +kernel)
theorem groupStats_355_113_55 : statsWU 355 113 55 = (989548, 202688836, 72537332, 49185412304) :=
  statsWU_of_cached (by decide) baseStats_113_55 plateStats_113_55 (by decide +kernel)


end Koala7000.Anchor25QCert.LateHighRegular7040

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateHighRegular7040

open BTree renaming node → n, leaf → l
private abbrev q1 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_113_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData171
def tailRank_113_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData71
theorem rank_eq_113_56 : buildWUTables 113 56 = (baseRank_113_56, tailRank_113_56) := by decide +kernel
private theorem baseStats_113_56 : tailBase 113 56 = (186789, 14826308, 12218976, 1273519688) := by decide +kernel
private theorem plateStats_113_56 : tailPlate 113 56 = (3306, 248501) := by decide +kernel
theorem groupStats_316_113_56 : statsWU 316 113 56 = (861213, 159490256, 62913180, 34642782764) :=
  statsWU_of_cached (by decide) baseStats_113_56 plateStats_113_56 (by decide +kernel)
theorem groupStats_318_113_56 : statsWU 318 113 56 = (867825, 161589566, 63410182, 35309315342) :=
  statsWU_of_cached (by decide) baseStats_113_56 plateStats_113_56 (by decide +kernel)
theorem groupStats_319_113_56 : statsWU 319 113 56 = (871131, 162644180, 63658683, 35645737208) :=
  statsWU_of_cached (by decide) baseStats_113_56 plateStats_113_56 (by decide +kernel)
theorem groupStats_320_113_56 : statsWU 320 113 56 = (874437, 163702100, 63907184, 35984271608) :=
  statsWU_of_cached (by decide) baseStats_113_56 plateStats_113_56 (by decide +kernel)
theorem groupStats_321_113_56 : statsWU 321 113 56 = (877743, 164763326, 64155685, 36324925154) :=
  statsWU_of_cached (by decide) baseStats_113_56 plateStats_113_56 (by decide +kernel)
theorem groupStats_322_113_56 : statsWU 322 113 56 = (881049, 165827858, 64404186, 36667704458) :=
  statsWU_of_cached (by decide) baseStats_113_56 plateStats_113_56 (by decide +kernel)
theorem groupStats_337_113_56 : statsWU 337 113 56 = (930639, 182192558, 68131701, 42068981138) :=
  statsWU_of_cached (by decide) baseStats_113_56 plateStats_113_56 (by decide +kernel)
theorem groupStats_338_113_56 : statsWU 338 113 56 = (933945, 183309986, 68380202, 42446671802) :=
  statsWU_of_cached (by decide) baseStats_113_56 plateStats_113_56 (by decide +kernel)

def baseRank_113_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData171
def tailRank_113_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData71
theorem rank_eq_113_57 : buildWUTables 113 57 = (baseRank_113_57, tailRank_113_57) := by decide +kernel
private theorem baseStats_113_57 : tailBase 113 57 = (186789, 14826308, 12218976, 1273519688) := by decide +kernel
private theorem plateStats_113_57 : tailPlate 113 57 = (3306, 248501) := by decide +kernel
theorem groupStats_316_113_57 : statsWU 316 113 57 = (861213, 159490256, 62913180, 34642782764) :=
  statsWU_of_cached (by decide) baseStats_113_57 plateStats_113_57 (by decide +kernel)
theorem groupStats_318_113_57 : statsWU 318 113 57 = (867825, 161589566, 63410182, 35309315342) :=
  statsWU_of_cached (by decide) baseStats_113_57 plateStats_113_57 (by decide +kernel)
theorem groupStats_319_113_57 : statsWU 319 113 57 = (871131, 162644180, 63658683, 35645737208) :=
  statsWU_of_cached (by decide) baseStats_113_57 plateStats_113_57 (by decide +kernel)
theorem groupStats_320_113_57 : statsWU 320 113 57 = (874437, 163702100, 63907184, 35984271608) :=
  statsWU_of_cached (by decide) baseStats_113_57 plateStats_113_57 (by decide +kernel)
theorem groupStats_321_113_57 : statsWU 321 113 57 = (877743, 164763326, 64155685, 36324925154) :=
  statsWU_of_cached (by decide) baseStats_113_57 plateStats_113_57 (by decide +kernel)
theorem groupStats_322_113_57 : statsWU 322 113 57 = (881049, 165827858, 64404186, 36667704458) :=
  statsWU_of_cached (by decide) baseStats_113_57 plateStats_113_57 (by decide +kernel)
theorem groupStats_337_113_57 : statsWU 337 113 57 = (930639, 182192558, 68131701, 42068981138) :=
  statsWU_of_cached (by decide) baseStats_113_57 plateStats_113_57 (by decide +kernel)
theorem groupStats_338_113_57 : statsWU 338 113 57 = (933945, 183309986, 68380202, 42446671802) :=
  statsWU_of_cached (by decide) baseStats_113_57 plateStats_113_57 (by decide +kernel)

def baseRank_113_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData171
def tailRank_113_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData71
theorem rank_eq_113_58 : buildWUTables 113 58 = (baseRank_113_58, tailRank_113_58) := by decide +kernel
private theorem baseStats_113_58 : tailBase 113 58 = (186789, 14826308, 12218976, 1273519688) := by decide +kernel
private theorem plateStats_113_58 : tailPlate 113 58 = (3306, 248501) := by decide +kernel
theorem groupStats_316_113_58 : statsWU 316 113 58 = (861213, 159490256, 62913180, 34642782764) :=
  statsWU_of_cached (by decide) baseStats_113_58 plateStats_113_58 (by decide +kernel)
theorem groupStats_318_113_58 : statsWU 318 113 58 = (867825, 161589566, 63410182, 35309315342) :=
  statsWU_of_cached (by decide) baseStats_113_58 plateStats_113_58 (by decide +kernel)
theorem groupStats_319_113_58 : statsWU 319 113 58 = (871131, 162644180, 63658683, 35645737208) :=
  statsWU_of_cached (by decide) baseStats_113_58 plateStats_113_58 (by decide +kernel)
theorem groupStats_320_113_58 : statsWU 320 113 58 = (874437, 163702100, 63907184, 35984271608) :=
  statsWU_of_cached (by decide) baseStats_113_58 plateStats_113_58 (by decide +kernel)
theorem groupStats_321_113_58 : statsWU 321 113 58 = (877743, 164763326, 64155685, 36324925154) :=
  statsWU_of_cached (by decide) baseStats_113_58 plateStats_113_58 (by decide +kernel)
theorem groupStats_322_113_58 : statsWU 322 113 58 = (881049, 165827858, 64404186, 36667704458) :=
  statsWU_of_cached (by decide) baseStats_113_58 plateStats_113_58 (by decide +kernel)
theorem groupStats_337_113_58 : statsWU 337 113 58 = (930639, 182192558, 68131701, 42068981138) :=
  statsWU_of_cached (by decide) baseStats_113_58 plateStats_113_58 (by decide +kernel)
theorem groupStats_338_113_58 : statsWU 338 113 58 = (933945, 183309986, 68380202, 42446671802) :=
  statsWU_of_cached (by decide) baseStats_113_58 plateStats_113_58 (by decide +kernel)


end Koala7000.Anchor25QCert.LateHighRegular7040

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateHighRegular7040

open BTree renaming node → n, leaf → l
private abbrev q2 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_114_55 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData172
def tailRank_114_55 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData69
theorem rank_eq_114_55 : buildWUTables 114 55 = (baseRank_114_55, tailRank_114_55) := by decide +kernel
private theorem baseStats_114_55 : tailBase 114 55 = (191520, 15336440, 12630100, 1329038200) := by decide +kernel
private theorem plateStats_114_55 : tailPlate 114 55 = (3360, 254660) := by decide +kernel
theorem groupStats_317_114_55 : statsWU 317 114 55 = (876960, 163048760, 64580740, 35538091960) :=
  statsWU_of_cached (by decide) baseStats_114_55 plateStats_114_55 (by decide +kernel)
theorem groupStats_318_114_55 : statsWU 318 114 55 = (880320, 164117240, 64835400, 35877868600) :=
  statsWU_of_cached (by decide) baseStats_114_55 plateStats_114_55 (by decide +kernel)
theorem groupStats_319_114_55 : statsWU 319 114 55 = (883680, 165189080, 65090060, 36219785560) :=
  statsWU_of_cached (by decide) baseStats_114_55 plateStats_114_55 (by decide +kernel)
theorem groupStats_320_114_55 : statsWU 320 114 55 = (887040, 166264280, 65344720, 36563849560) :=
  statsWU_of_cached (by decide) baseStats_114_55 plateStats_114_55 (by decide +kernel)
theorem groupStats_321_114_55 : statsWU 321 114 55 = (890400, 167342840, 65599380, 36910067320) :=
  statsWU_of_cached (by decide) baseStats_114_55 plateStats_114_55 (by decide +kernel)
theorem groupStats_334_114_55 : statsWU 334 114 55 = (934080, 181669880, 68909960, 41609947960) :=
  statsWU_of_cached (by decide) baseStats_114_55 plateStats_114_55 (by decide +kernel)
theorem groupStats_335_114_55 : statsWU 335 114 55 = (937440, 182795480, 69164620, 41987023960) :=
  statsWU_of_cached (by decide) baseStats_114_55 plateStats_114_55 (by decide +kernel)
theorem groupStats_336_114_55 : statsWU 336 114 55 = (940800, 183924440, 69419280, 42366354520) :=
  statsWU_of_cached (by decide) baseStats_114_55 plateStats_114_55 (by decide +kernel)
theorem groupStats_350_114_55 : statsWU 350 114 55 = (987840, 200082680, 72984520, 47917474360) :=
  statsWU_of_cached (by decide) baseStats_114_55 plateStats_114_55 (by decide +kernel)

def baseRank_114_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData173
def tailRank_114_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData72
theorem rank_eq_114_56 : buildWUTables 114 56 = (baseRank_114_56, tailRank_114_56) := by decide +kernel
private theorem baseStats_114_56 : tailBase 114 56 = (191691, 15350974, 12649421, 1330319846) := by decide +kernel
private theorem plateStats_114_56 : tailPlate 114 56 = (3363, 254999) := by decide +kernel
theorem groupStats_317_114_56 : statsWU 317 114 56 = (877743, 163195180, 64669217, 35569917404) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_318_114_56 : statsWU 318 114 56 = (881106, 164264614, 64924216, 35909997416) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_319_114_56 : statsWU 319 114 56 = (884469, 165337411, 65179215, 36252219659) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_320_114_56 : statsWU 320 114 56 = (887832, 166413571, 65434214, 36596590859) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_334_114_56 : statsWU 334 114 56 = (934914, 181832926, 69004200, 41647194704) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_335_114_56 : statsWU 335 114 56 = (938277, 182959531, 69259199, 42024607379) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_350_114_56 : statsWU 350 114 56 = (988722, 200262166, 73084184, 47960352824) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)

def baseRank_114_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData174
def tailRank_114_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData77
theorem rank_eq_114_57 : buildWUTables 114 57 = (baseRank_114_57, tailRank_114_57) := by decide +kernel
private theorem baseStats_114_57 : tailBase 114 57 = (191748, 15355819, 12655919, 1330747099) := by decide +kernel
private theorem plateStats_114_57 : tailPlate 114 57 = (3364, 255113) := by decide +kernel
theorem groupStats_317_114_57 : statsWU 317 114 57 = (878004, 163243987, 64698971, 35580525923) :=
  statsWU_of_cached (by decide) baseStats_114_57 plateStats_114_57 (by decide +kernel)
theorem groupStats_318_114_57 : statsWU 318 114 57 = (881368, 164313739, 64954084, 35920707059) :=
  statsWU_of_cached (by decide) baseStats_114_57 plateStats_114_57 (by decide +kernel)
theorem groupStats_319_114_57 : statsWU 319 114 57 = (884732, 165386855, 65209197, 36263031063) :=
  statsWU_of_cached (by decide) baseStats_114_57 plateStats_114_57 (by decide +kernel)
theorem groupStats_320_114_57 : statsWU 320 114 57 = (888096, 166463335, 65464310, 36607504663) :=
  statsWU_of_cached (by decide) baseStats_114_57 plateStats_114_57 (by decide +kernel)
theorem groupStats_334_114_57 : statsWU 334 114 57 = (935192, 181887275, 69035892, 41659610323) :=
  statsWU_of_cached (by decide) baseStats_114_57 plateStats_114_57 (by decide +kernel)
theorem groupStats_335_114_57 : statsWU 335 114 57 = (938556, 183014215, 69291005, 42037135223) :=
  statsWU_of_cached (by decide) baseStats_114_57 plateStats_114_57 (by decide +kernel)
theorem groupStats_350_114_57 : statsWU 350 114 57 = (989016, 200321995, 73117700, 47974645683) :=
  statsWU_of_cached (by decide) baseStats_114_57 plateStats_114_57 (by decide +kernel)


end Koala7000.Anchor25QCert.LateHighRegular7040

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateHighRegular7040

open BTree renaming node → n, leaf → l
private abbrev q3 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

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
theorem groupStats_325_114_58 : statsWU 325 114 58 = (904916, 171896195, 66739875, 38362352083) :=
  statsWU_of_cached (by decide) baseStats_114_58 plateStats_114_58 (by decide +kernel)
theorem groupStats_334_114_58 : statsWU 334 114 58 = (935192, 181887275, 69035892, 41659610323) :=
  statsWU_of_cached (by decide) baseStats_114_58 plateStats_114_58 (by decide +kernel)
theorem groupStats_335_114_58 : statsWU 335 114 58 = (938556, 183014215, 69291005, 42037135223) :=
  statsWU_of_cached (by decide) baseStats_114_58 plateStats_114_58 (by decide +kernel)
theorem groupStats_344_114_58 : statsWU 344 114 58 = (968832, 193308055, 71587022, 45537242663) :=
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
theorem groupStats_346_115_56 : statsWU 346 115 56 = (990090, 198774960, 73768488, 47103357330) :=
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
theorem groupStats_339_115_57 : statsWU 339 115 57 = (966715, 190675551, 72002302, 44312708209) :=
  statsWU_of_cached (by decide) baseStats_115_57 plateStats_115_57 (by decide +kernel)
theorem groupStats_340_115_57 : statsWU 340 115 57 = (970137, 191839031, 72264085, 44708291409) :=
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


end Koala7000.Anchor25QCert.LateHighRegular7040

end BundlePiece3

section BundlePiece4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateHighRegular7040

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
theorem groupStats_339_115_58 : statsWU 339 115 58 = (966715, 190675551, 72002302, 44312708209) :=
  statsWU_of_cached (by decide) baseStats_115_58 plateStats_115_58 (by decide +kernel)
theorem groupStats_340_115_58 : statsWU 340 115 58 = (970137, 191839031, 72264085, 44708291409) :=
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


end Koala7000.Anchor25QCert.LateHighRegular7040

end BundlePiece4

section BundlePiece5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateHighRegular7040

open BTree renaming node → n, leaf → l
private abbrev q5 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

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

def baseRank_116_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData178
def tailRank_116_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData79
theorem rank_eq_116_57 : buildWUTables 116 57 = (baseRank_116_57, tailRank_116_57) := by decide +kernel
private theorem baseStats_116_57 : tailBase 116 57 = (201840, 16449670, 13554658, 1450691650) := by decide +kernel
private theorem plateStats_116_57 : tailPlate 116 57 = (3480, 268511) := by decide +kernel
theorem groupStats_337_116_57 : statsWU 337 116 57 = (974400, 191434510, 73164100, 44257597450) :=
  statsWU_of_cached (by decide) baseStats_116_57 plateStats_116_57 (by decide +kernel)
theorem groupStats_338_116_57 : statsWU 338 116 57 = (977880, 192610750, 73432611, 44655166570) :=
  statsWU_of_cached (by decide) baseStats_116_57 plateStats_116_57 (by decide +kernel)
theorem groupStats_342_116_57 : statsWU 342 116 57 = (991800, 197350510, 74506655, 46269072250) :=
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


end Koala7000.Anchor25QCert.LateHighRegular7040

end BundlePiece5

section BundlePiece6

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateHighRegular7040

open BTree renaming node → n, leaf → l
private abbrev q6 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_116_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData179
def tailRank_116_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData83
theorem rank_eq_116_58 : buildWUTables 116 58 = (baseRank_116_58, tailRank_116_58) := by decide +kernel
private theorem baseStats_116_58 : tailBase 116 58 = (201898, 16454687, 13561386, 1451141875) := by decide +kernel
private theorem plateStats_116_58 : tailPlate 116 58 = (3481, 268627) := by decide +kernel
theorem groupStats_329_116_58 : statsWU 329 116 58 = (946832, 182202502, 71047564, 41172885090) :=
  statsWU_of_cached (by decide) baseStats_116_58 plateStats_116_58 (by decide +kernel)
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


end Koala7000.Anchor25QCert.LateHighRegular7040

end BundlePiece6

section BundlePiece7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateHighRegular7040

open BTree renaming node → n, leaf → l
private abbrev q7 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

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
theorem groupStats_373_117_57 : statsWU 373 117 57 = (1116239, 239784412, 84767899, 61096773816) :=
  statsWU_of_cached (by decide) baseStats_117_57 plateStats_117_57 (by decide +kernel)


end Koala7000.Anchor25QCert.LateHighRegular7040

end BundlePiece7
