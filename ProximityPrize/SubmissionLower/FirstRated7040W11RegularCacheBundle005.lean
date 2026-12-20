import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle005
import ProximityPrize.SubmissionLower.AnchorStatsTail7034
import ProximityPrize.SubmissionLower.PackedRankData7040Part002
import ProximityPrize.SubmissionLower.PackedRankData7040Part000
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

def baseRank_100_48 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData146
def tailRank_100_48 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData42
theorem rank_eq_100_48 : buildWUTables 100 48 = (baseRank_100_48, tailRank_100_48) := by decide +kernel
private theorem baseStats_100_48 : tailBase 100 48 = (129850, 9110276, 7501802, 691949874) := by decide +kernel
private theorem plateStats_100_48 : tailPlate 100 48 = (2597, 172578) := by decide +kernel
theorem groupStats_336_100_48 : statsWU 336 100 48 = (745339, 143286878, 48402788, 32823347956) :=
  statsWU_of_cached (by decide) baseStats_100_48 plateStats_100_48 (by decide +kernel)

private theorem baseStats_104_50 : tailBase 104 50 = (145860, 10646845, 8767410, 841224175) := by decide +kernel
private theorem plateStats_104_50 : tailPlate 104 50 = (2805, 193885) := by decide +kernel
theorem groupStats_346_104_50 : statsWU 346 104 50 = (827475, 164010220, 55881465, 38701983760) :=
  statsWU_of_cached (by decide) baseStats_104_50 plateStats_104_50 (by decide +kernel)

def baseRank_108_52 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData157
def tailRank_108_52 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData55
theorem rank_eq_108_52 : buildWUTables 108 52 = (baseRank_108_52, tailRank_108_52) := by decide +kernel
private theorem baseStats_108_52 : tailBase 108 52 = (163134, 12369988, 10186706, 1015211078) := by decide +kernel
private theorem plateStats_108_52 : tailPlate 108 52 = (3021, 216876) := by decide +kernel
theorem groupStats_368_108_52 : statsWU 368 108 52 = (951615, 200028466, 66791342, 50153872652) :=
  statsWU_of_cached (by decide) baseStats_108_52 plateStats_108_52 (by decide +kernel)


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

def baseRank_108_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData158
def tailRank_108_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData56
theorem rank_eq_108_53 : buildWUTables 108 53 = (baseRank_108_53, tailRank_108_53) := by decide +kernel
private theorem baseStats_108_53 : tailBase 108 53 = (163296, 12383028, 10204038, 1016300124) := by decide +kernel
private theorem plateStats_108_53 : tailPlate 108 53 = (3024, 217197) := by decide +kernel
theorem groupStats_368_108_53 : statsWU 368 108 53 = (952560, 200227860, 66892455, 50203758780) :=
  statsWU_of_cached (by decide) baseStats_108_53 plateStats_108_53 (by decide +kernel)

def baseRank_109_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData160
def tailRank_109_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData57
theorem rank_eq_109_53 : buildWUTables 109 53 = (baseRank_109_53, tailRank_109_53) := by decide +kernel
private theorem baseStats_109_53 : tailBase 109 53 = (167751, 12839364, 10577214, 1063562886) := by decide +kernel
private theorem plateStats_109_53 : tailPlate 109 53 = (3078, 223083) := by decide +kernel
theorem groupStats_337_109_53 : statsWU 337 109 53 = (872613, 170023590, 61663221, 39195892224) :=
  statsWU_of_cached (by decide) baseStats_109_53 plateStats_109_53 (by decide +kernel)
theorem groupStats_338_109_53 : statsWU 338 109 53 = (875691, 171063954, 61886304, 39547535256) :=
  statsWU_of_cached (by decide) baseStats_109_53 plateStats_109_53 (by decide +kernel)
theorem groupStats_339_109_53 : statsWU 339 109 53 = (878769, 172107396, 62109387, 39901262094) :=
  statsWU_of_cached (by decide) baseStats_109_53 plateStats_109_53 (by decide +kernel)
theorem groupStats_340_109_53 : statsWU 340 109 53 = (881847, 173153916, 62332470, 40257078894) :=
  statsWU_of_cached (by decide) baseStats_109_53 plateStats_109_53 (by decide +kernel)

private theorem baseStats_109_54 : tailBase 109 54 = (167860, 12848220, 10589040, 1064309400) := by decide +kernel
private theorem plateStats_109_54 : tailPlate 109 54 = (3080, 223300) := by decide +kernel
theorem groupStats_337_109_54 : statsWU 337 109 54 = (873180, 170134580, 61724740, 39221416080) :=
  statsWU_of_cached (by decide) baseStats_109_54 plateStats_109_54 (by decide +kernel)
theorem groupStats_338_109_54 : statsWU 338 109 54 = (876260, 171175620, 61948040, 39573287600) :=
  statsWU_of_cached (by decide) baseStats_109_54 plateStats_109_54 (by decide +kernel)
theorem groupStats_339_109_54 : statsWU 339 109 54 = (879340, 172219740, 62171340, 39927244280) :=
  statsWU_of_cached (by decide) baseStats_109_54 plateStats_109_54 (by decide +kernel)
theorem groupStats_340_109_54 : statsWU 340 109 54 = (882420, 173266940, 62394640, 40283292280) :=
  statsWU_of_cached (by decide) baseStats_109_54 plateStats_109_54 (by decide +kernel)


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

def baseRank_109_55 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData161
def tailRank_109_55 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData60
theorem rank_eq_109_55 : buildWUTables 109 55 = (baseRank_109_55, tailRank_109_55) := by decide +kernel
private theorem baseStats_109_55 : tailBase 109 55 = (167860, 12848220, 10589040, 1064309400) := by decide +kernel
private theorem plateStats_109_55 : tailPlate 109 55 = (3080, 223300) := by decide +kernel
theorem groupStats_337_109_55 : statsWU 337 109 55 = (873180, 170134580, 61724740, 39221416080) :=
  statsWU_of_cached (by decide) baseStats_109_55 plateStats_109_55 (by decide +kernel)
theorem groupStats_338_109_55 : statsWU 338 109 55 = (876260, 171175620, 61948040, 39573287600) :=
  statsWU_of_cached (by decide) baseStats_109_55 plateStats_109_55 (by decide +kernel)
theorem groupStats_339_109_55 : statsWU 339 109 55 = (879340, 172219740, 62171340, 39927244280) :=
  statsWU_of_cached (by decide) baseStats_109_55 plateStats_109_55 (by decide +kernel)
theorem groupStats_340_109_55 : statsWU 340 109 55 = (882420, 173266940, 62394640, 40283292280) :=
  statsWU_of_cached (by decide) baseStats_109_55 plateStats_109_55 (by decide +kernel)

def baseRank_109_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData161
def tailRank_109_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData60
theorem rank_eq_109_56 : buildWUTables 109 56 = (baseRank_109_56, tailRank_109_56) := by decide +kernel
private theorem baseStats_109_56 : tailBase 109 56 = (167860, 12848220, 10589040, 1064309400) := by decide +kernel
private theorem plateStats_109_56 : tailPlate 109 56 = (3080, 223300) := by decide +kernel
theorem groupStats_337_109_56 : statsWU 337 109 56 = (873180, 170134580, 61724740, 39221416080) :=
  statsWU_of_cached (by decide) baseStats_109_56 plateStats_109_56 (by decide +kernel)
theorem groupStats_338_109_56 : statsWU 338 109 56 = (876260, 171175620, 61948040, 39573287600) :=
  statsWU_of_cached (by decide) baseStats_109_56 plateStats_109_56 (by decide +kernel)
theorem groupStats_339_109_56 : statsWU 339 109 56 = (879340, 172219740, 62171340, 39927244280) :=
  statsWU_of_cached (by decide) baseStats_109_56 plateStats_109_56 (by decide +kernel)
theorem groupStats_340_109_56 : statsWU 340 109 56 = (882420, 173266940, 62394640, 40283292280) :=
  statsWU_of_cached (by decide) baseStats_109_56 plateStats_109_56 (by decide +kernel)

def baseRank_109_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData161
def tailRank_109_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData60
theorem rank_eq_109_57 : buildWUTables 109 57 = (baseRank_109_57, tailRank_109_57) := by decide +kernel
private theorem baseStats_109_57 : tailBase 109 57 = (167860, 12848220, 10589040, 1064309400) := by decide +kernel
private theorem plateStats_109_57 : tailPlate 109 57 = (3080, 223300) := by decide +kernel
theorem groupStats_337_109_57 : statsWU 337 109 57 = (873180, 170134580, 61724740, 39221416080) :=
  statsWU_of_cached (by decide) baseStats_109_57 plateStats_109_57 (by decide +kernel)
theorem groupStats_338_109_57 : statsWU 338 109 57 = (876260, 171175620, 61948040, 39573287600) :=
  statsWU_of_cached (by decide) baseStats_109_57 plateStats_109_57 (by decide +kernel)
theorem groupStats_339_109_57 : statsWU 339 109 57 = (879340, 172219740, 62171340, 39927244280) :=
  statsWU_of_cached (by decide) baseStats_109_57 plateStats_109_57 (by decide +kernel)
theorem groupStats_340_109_57 : statsWU 340 109 57 = (882420, 173266940, 62394640, 40283292280) :=
  statsWU_of_cached (by decide) baseStats_109_57 plateStats_109_57 (by decide +kernel)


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

def baseRank_109_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData161
def tailRank_109_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData60
theorem rank_eq_109_58 : buildWUTables 109 58 = (baseRank_109_58, tailRank_109_58) := by decide +kernel
private theorem baseStats_109_58 : tailBase 109 58 = (167860, 12848220, 10589040, 1064309400) := by decide +kernel
private theorem plateStats_109_58 : tailPlate 109 58 = (3080, 223300) := by decide +kernel
theorem groupStats_337_109_58 : statsWU 337 109 58 = (873180, 170134580, 61724740, 39221416080) :=
  statsWU_of_cached (by decide) baseStats_109_58 plateStats_109_58 (by decide +kernel)
theorem groupStats_338_109_58 : statsWU 338 109 58 = (876260, 171175620, 61948040, 39573287600) :=
  statsWU_of_cached (by decide) baseStats_109_58 plateStats_109_58 (by decide +kernel)
theorem groupStats_339_109_58 : statsWU 339 109 58 = (879340, 172219740, 62171340, 39927244280) :=
  statsWU_of_cached (by decide) baseStats_109_58 plateStats_109_58 (by decide +kernel)
theorem groupStats_340_109_58 : statsWU 340 109 58 = (882420, 173266940, 62394640, 40283292280) :=
  statsWU_of_cached (by decide) baseStats_109_58 plateStats_109_58 (by decide +kernel)

def baseRank_110_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData162
def tailRank_110_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData58
theorem rank_eq_110_53 : buildWUTables 110 53 = (baseRank_110_53, tailRank_110_53) := by decide +kernel
private theorem baseStats_110_53 : tailBase 110 53 = (172260, 13306041, 10957707, 1112384349) := by decide +kernel
private theorem plateStats_110_53 : tailPlate 110 53 = (3132, 229023) := by decide +kernel
theorem groupStats_331_110_53 : statsWU 331 110 53 = (867564, 166620573, 61800813, 37773794241) :=
  statsWU_of_cached (by decide) baseStats_110_53 plateStats_110_53 (by decide +kernel)
theorem groupStats_332_110_53 : statsWU 332 110 53 = (870696, 167660397, 62029836, 38119015809) :=
  statsWU_of_cached (by decide) baseStats_110_53 plateStats_110_53 (by decide +kernel)
theorem groupStats_333_110_53 : statsWU 333 110 53 = (873828, 168703353, 62258859, 38466320157) :=
  statsWU_of_cached (by decide) baseStats_110_53 plateStats_110_53 (by decide +kernel)
theorem groupStats_334_110_53 : statsWU 334 110 53 = (876960, 169749441, 62487882, 38815713549) :=
  statsWU_of_cached (by decide) baseStats_110_53 plateStats_110_53 (by decide +kernel)
theorem groupStats_335_110_53 : statsWU 335 110 53 = (880092, 170798661, 62716905, 39167202249) :=
  statsWU_of_cached (by decide) baseStats_110_53 plateStats_110_53 (by decide +kernel)
theorem groupStats_336_110_53 : statsWU 336 110 53 = (883224, 171851013, 62945928, 39520792521) :=
  statsWU_of_cached (by decide) baseStats_110_53 plateStats_110_53 (by decide +kernel)
theorem groupStats_351_110_53 : statsWU 351 110 53 = (930204, 188012133, 66381273, 45081094761) :=
  statsWU_of_cached (by decide) baseStats_110_53 plateStats_110_53 (by decide +kernel)
theorem groupStats_352_110_53 : statsWU 352 110 53 = (933336, 189114597, 66610296, 45469162089) :=
  statsWU_of_cached (by decide) baseStats_110_53 plateStats_110_53 (by decide +kernel)

def baseRank_110_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData163
def tailRank_110_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData61
theorem rank_eq_110_54 : buildWUTables 110 54 = (baseRank_110_54, tailRank_110_54) := by decide +kernel
private theorem baseStats_110_54 : tailBase 110 54 = (172425, 13319570, 10975690, 1113535280) := by decide +kernel
private theorem plateStats_110_54 : tailPlate 110 54 = (3135, 229350) := by decide +kernel
theorem groupStats_330_110_54 : statsWU 330 110 54 = (865260, 165743270, 61662040, 37466587730) :=
  statsWU_of_cached (by decide) baseStats_110_54 plateStats_110_54 (by decide +kernel)
theorem groupStats_331_110_54 : statsWU 331 110 54 = (868395, 166780955, 61891390, 37810061465) :=
  statsWU_of_cached (by decide) baseStats_110_54 plateStats_110_54 (by decide +kernel)
theorem groupStats_332_110_54 : statsWU 332 110 54 = (871530, 167821775, 62120740, 38155613705) :=
  statsWU_of_cached (by decide) baseStats_110_54 plateStats_110_54 (by decide +kernel)
theorem groupStats_333_110_54 : statsWU 333 110 54 = (874665, 168865730, 62350090, 38503250720) :=
  statsWU_of_cached (by decide) baseStats_110_54 plateStats_110_54 (by decide +kernel)
theorem groupStats_334_110_54 : statsWU 334 110 54 = (877800, 169912820, 62579440, 38852978780) :=
  statsWU_of_cached (by decide) baseStats_110_54 plateStats_110_54 (by decide +kernel)
theorem groupStats_335_110_54 : statsWU 335 110 54 = (880935, 170963045, 62808790, 39204804155) :=
  statsWU_of_cached (by decide) baseStats_110_54 plateStats_110_54 (by decide +kernel)
theorem groupStats_336_110_54 : statsWU 336 110 54 = (884070, 172016405, 63038140, 39558733115) :=
  statsWU_of_cached (by decide) baseStats_110_54 plateStats_110_54 (by decide +kernel)
theorem groupStats_351_110_54 : statsWU 351 110 54 = (931095, 188193005, 66478390, 45124361315) :=
  statsWU_of_cached (by decide) baseStats_110_54 plateStats_110_54 (by decide +kernel)
theorem groupStats_352_110_54 : statsWU 352 110 54 = (934230, 189296525, 66707740, 45512800355) :=
  statsWU_of_cached (by decide) baseStats_110_54 plateStats_110_54 (by decide +kernel)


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

def baseRank_110_55 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData164
def tailRank_110_55 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData65
theorem rank_eq_110_55 : buildWUTables 110 55 = (baseRank_110_55, tailRank_110_55) := by decide +kernel
private theorem baseStats_110_55 : tailBase 110 55 = (172480, 13324080, 10981740, 1113918960) := by decide +kernel
private theorem plateStats_110_55 : tailPlate 110 55 = (3136, 229460) := by decide +kernel
theorem groupStats_330_110_55 : statsWU 330 110 55 = (865536, 165796400, 61692400, 37478567280) :=
  statsWU_of_cached (by decide) baseStats_110_55 plateStats_110_55 (by decide +kernel)
theorem groupStats_331_110_55 : statsWU 331 110 55 = (868672, 166834416, 61921860, 37822150576) :=
  statsWU_of_cached (by decide) baseStats_110_55 plateStats_110_55 (by decide +kernel)
theorem groupStats_332_110_55 : statsWU 332 110 55 = (871808, 167875568, 62151320, 38167813040) :=
  statsWU_of_cached (by decide) baseStats_110_55 plateStats_110_55 (by decide +kernel)
theorem groupStats_333_110_55 : statsWU 333 110 55 = (874944, 168919856, 62380780, 38515560944) :=
  statsWU_of_cached (by decide) baseStats_110_55 plateStats_110_55 (by decide +kernel)
theorem groupStats_334_110_55 : statsWU 334 110 55 = (878080, 169967280, 62610240, 38865400560) :=
  statsWU_of_cached (by decide) baseStats_110_55 plateStats_110_55 (by decide +kernel)
theorem groupStats_335_110_55 : statsWU 335 110 55 = (881216, 171017840, 62839700, 39217338160) :=
  statsWU_of_cached (by decide) baseStats_110_55 plateStats_110_55 (by decide +kernel)
theorem groupStats_336_110_55 : statsWU 336 110 55 = (884352, 172071536, 63069160, 39571380016) :=
  statsWU_of_cached (by decide) baseStats_110_55 plateStats_110_55 (by decide +kernel)
theorem groupStats_351_110_55 : statsWU 351 110 55 = (931392, 188253296, 66511060, 45138783536) :=
  statsWU_of_cached (by decide) baseStats_110_55 plateStats_110_55 (by decide +kernel)
theorem groupStats_352_110_55 : statsWU 352 110 55 = (934528, 189357168, 66740520, 45527346480) :=
  statsWU_of_cached (by decide) baseStats_110_55 plateStats_110_55 (by decide +kernel)

def baseRank_110_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData164
def tailRank_110_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData65
theorem rank_eq_110_56 : buildWUTables 110 56 = (baseRank_110_56, tailRank_110_56) := by decide +kernel
private theorem baseStats_110_56 : tailBase 110 56 = (172480, 13324080, 10981740, 1113918960) := by decide +kernel
private theorem plateStats_110_56 : tailPlate 110 56 = (3136, 229460) := by decide +kernel
theorem groupStats_330_110_56 : statsWU 330 110 56 = (865536, 165796400, 61692400, 37478567280) :=
  statsWU_of_cached (by decide) baseStats_110_56 plateStats_110_56 (by decide +kernel)
theorem groupStats_331_110_56 : statsWU 331 110 56 = (868672, 166834416, 61921860, 37822150576) :=
  statsWU_of_cached (by decide) baseStats_110_56 plateStats_110_56 (by decide +kernel)
theorem groupStats_332_110_56 : statsWU 332 110 56 = (871808, 167875568, 62151320, 38167813040) :=
  statsWU_of_cached (by decide) baseStats_110_56 plateStats_110_56 (by decide +kernel)
theorem groupStats_333_110_56 : statsWU 333 110 56 = (874944, 168919856, 62380780, 38515560944) :=
  statsWU_of_cached (by decide) baseStats_110_56 plateStats_110_56 (by decide +kernel)
theorem groupStats_334_110_56 : statsWU 334 110 56 = (878080, 169967280, 62610240, 38865400560) :=
  statsWU_of_cached (by decide) baseStats_110_56 plateStats_110_56 (by decide +kernel)
theorem groupStats_335_110_56 : statsWU 335 110 56 = (881216, 171017840, 62839700, 39217338160) :=
  statsWU_of_cached (by decide) baseStats_110_56 plateStats_110_56 (by decide +kernel)
theorem groupStats_336_110_56 : statsWU 336 110 56 = (884352, 172071536, 63069160, 39571380016) :=
  statsWU_of_cached (by decide) baseStats_110_56 plateStats_110_56 (by decide +kernel)
theorem groupStats_351_110_56 : statsWU 351 110 56 = (931392, 188253296, 66511060, 45138783536) :=
  statsWU_of_cached (by decide) baseStats_110_56 plateStats_110_56 (by decide +kernel)

def baseRank_110_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData164
def tailRank_110_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData65
theorem rank_eq_110_57 : buildWUTables 110 57 = (baseRank_110_57, tailRank_110_57) := by decide +kernel
private theorem baseStats_110_57 : tailBase 110 57 = (172480, 13324080, 10981740, 1113918960) := by decide +kernel
private theorem plateStats_110_57 : tailPlate 110 57 = (3136, 229460) := by decide +kernel
theorem groupStats_330_110_57 : statsWU 330 110 57 = (865536, 165796400, 61692400, 37478567280) :=
  statsWU_of_cached (by decide) baseStats_110_57 plateStats_110_57 (by decide +kernel)
theorem groupStats_331_110_57 : statsWU 331 110 57 = (868672, 166834416, 61921860, 37822150576) :=
  statsWU_of_cached (by decide) baseStats_110_57 plateStats_110_57 (by decide +kernel)
theorem groupStats_332_110_57 : statsWU 332 110 57 = (871808, 167875568, 62151320, 38167813040) :=
  statsWU_of_cached (by decide) baseStats_110_57 plateStats_110_57 (by decide +kernel)
theorem groupStats_333_110_57 : statsWU 333 110 57 = (874944, 168919856, 62380780, 38515560944) :=
  statsWU_of_cached (by decide) baseStats_110_57 plateStats_110_57 (by decide +kernel)
theorem groupStats_334_110_57 : statsWU 334 110 57 = (878080, 169967280, 62610240, 38865400560) :=
  statsWU_of_cached (by decide) baseStats_110_57 plateStats_110_57 (by decide +kernel)
theorem groupStats_335_110_57 : statsWU 335 110 57 = (881216, 171017840, 62839700, 39217338160) :=
  statsWU_of_cached (by decide) baseStats_110_57 plateStats_110_57 (by decide +kernel)
theorem groupStats_336_110_57 : statsWU 336 110 57 = (884352, 172071536, 63069160, 39571380016) :=
  statsWU_of_cached (by decide) baseStats_110_57 plateStats_110_57 (by decide +kernel)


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

def baseRank_110_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData164
def tailRank_110_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData65
theorem rank_eq_110_58 : buildWUTables 110 58 = (baseRank_110_58, tailRank_110_58) := by decide +kernel
private theorem baseStats_110_58 : tailBase 110 58 = (172480, 13324080, 10981740, 1113918960) := by decide +kernel
private theorem plateStats_110_58 : tailPlate 110 58 = (3136, 229460) := by decide +kernel
theorem groupStats_330_110_58 : statsWU 330 110 58 = (865536, 165796400, 61692400, 37478567280) :=
  statsWU_of_cached (by decide) baseStats_110_58 plateStats_110_58 (by decide +kernel)
theorem groupStats_331_110_58 : statsWU 331 110 58 = (868672, 166834416, 61921860, 37822150576) :=
  statsWU_of_cached (by decide) baseStats_110_58 plateStats_110_58 (by decide +kernel)
theorem groupStats_332_110_58 : statsWU 332 110 58 = (871808, 167875568, 62151320, 38167813040) :=
  statsWU_of_cached (by decide) baseStats_110_58 plateStats_110_58 (by decide +kernel)
theorem groupStats_333_110_58 : statsWU 333 110 58 = (874944, 168919856, 62380780, 38515560944) :=
  statsWU_of_cached (by decide) baseStats_110_58 plateStats_110_58 (by decide +kernel)
theorem groupStats_334_110_58 : statsWU 334 110 58 = (878080, 169967280, 62610240, 38865400560) :=
  statsWU_of_cached (by decide) baseStats_110_58 plateStats_110_58 (by decide +kernel)
theorem groupStats_335_110_58 : statsWU 335 110 58 = (881216, 171017840, 62839700, 39217338160) :=
  statsWU_of_cached (by decide) baseStats_110_58 plateStats_110_58 (by decide +kernel)
theorem groupStats_336_110_58 : statsWU 336 110 58 = (884352, 172071536, 63069160, 39571380016) :=
  statsWU_of_cached (by decide) baseStats_110_58 plateStats_110_58 (by decide +kernel)

def baseRank_111_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData165
def tailRank_111_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData62
theorem rank_eq_111_54 : buildWUTables 111 54 = (baseRank_111_54, tailRank_111_54) := by decide +kernel
private theorem baseStats_111_54 : tailBase 111 54 = (177045, 13801535, 11369875, 1164373925) := by decide +kernel
private theorem plateStats_111_54 : tailPlate 111 54 = (3190, 235455) := by decide +kernel
theorem groupStats_326_111_54 : statsWU 326 111 54 = (866085, 164356775, 62228155, 36739623965) :=
  statsWU_of_cached (by decide) baseStats_111_54 plateStats_111_54 (by decide +kernel)
theorem groupStats_327_111_54 : statsWU 327 111 54 = (869275, 165399905, 62463610, 37080727475) :=
  statsWU_of_cached (by decide) baseStats_111_54 plateStats_111_54 (by decide +kernel)
theorem groupStats_328_111_54 : statsWU 328 111 54 = (872465, 166446225, 62699065, 37423920435) :=
  statsWU_of_cached (by decide) baseStats_111_54 plateStats_111_54 (by decide +kernel)
theorem groupStats_329_111_54 : statsWU 329 111 54 = (875655, 167495735, 62934520, 37769209225) :=
  statsWU_of_cached (by decide) baseStats_111_54 plateStats_111_54 (by decide +kernel)
theorem groupStats_330_111_54 : statsWU 330 111 54 = (878845, 168548435, 63169975, 38116600225) :=
  statsWU_of_cached (by decide) baseStats_111_54 plateStats_111_54 (by decide +kernel)
theorem groupStats_331_111_54 : statsWU 331 111 54 = (882035, 169604325, 63405430, 38466099815) :=
  statsWU_of_cached (by decide) baseStats_111_54 plateStats_111_54 (by decide +kernel)
theorem groupStats_332_111_54 : statsWU 332 111 54 = (885225, 170663405, 63640885, 38817714375) :=
  statsWU_of_cached (by decide) baseStats_111_54 plateStats_111_54 (by decide +kernel)
theorem groupStats_346_111_54 : statsWU 346 111 54 = (929885, 185825475, 66937255, 43965962865) :=
  statsWU_of_cached (by decide) baseStats_111_54 plateStats_111_54 (by decide +kernel)
theorem groupStats_347_111_54 : statsWU 347 111 54 = (933075, 186932405, 67172710, 44350067575) :=
  statsWU_of_cached (by decide) baseStats_111_54 plateStats_111_54 (by decide +kernel)

def baseRank_111_55 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData166
def tailRank_111_55 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData66
theorem rank_eq_111_55 : buildWUTables 111 55 = (baseRank_111_55, tailRank_111_55) := by decide +kernel
private theorem baseStats_111_55 : tailBase 111 55 = (177156, 13810720, 11382140, 1165162460) := by decide +kernel
private theorem plateStats_111_55 : tailPlate 111 55 = (3192, 235676) := by decide +kernel
theorem groupStats_325_111_55 : statsWU 325 111 55 = (863436, 163419760, 62052480, 36423483740) :=
  statsWU_of_cached (by decide) baseStats_111_55 plateStats_111_55 (by decide +kernel)
theorem groupStats_326_111_55 : statsWU 326 111 55 = (866628, 164460352, 62288156, 36762716732) :=
  statsWU_of_cached (by decide) baseStats_111_55 plateStats_111_55 (by decide +kernel)
theorem groupStats_327_111_55 : statsWU 327 111 55 = (869820, 165504136, 62523832, 37104034100) :=
  statsWU_of_cached (by decide) baseStats_111_55 plateStats_111_55 (by decide +kernel)
theorem groupStats_328_111_55 : statsWU 328 111 55 = (873012, 166551112, 62759508, 37447442228) :=
  statsWU_of_cached (by decide) baseStats_111_55 plateStats_111_55 (by decide +kernel)
theorem groupStats_329_111_55 : statsWU 329 111 55 = (876204, 167601280, 62995184, 37792947500) :=
  statsWU_of_cached (by decide) baseStats_111_55 plateStats_111_55 (by decide +kernel)
theorem groupStats_330_111_55 : statsWU 330 111 55 = (879396, 168654640, 63230860, 38140556300) :=
  statsWU_of_cached (by decide) baseStats_111_55 plateStats_111_55 (by decide +kernel)
theorem groupStats_331_111_55 : statsWU 331 111 55 = (882588, 169711192, 63466536, 38490275012) :=
  statsWU_of_cached (by decide) baseStats_111_55 plateStats_111_55 (by decide +kernel)
theorem groupStats_332_111_55 : statsWU 332 111 55 = (885780, 170770936, 63702212, 38842110020) :=
  statsWU_of_cached (by decide) baseStats_111_55 plateStats_111_55 (by decide +kernel)
theorem groupStats_346_111_55 : statsWU 346 111 55 = (930468, 185942512, 67001676, 43993586252) :=
  statsWU_of_cached (by decide) baseStats_111_55 plateStats_111_55 (by decide +kernel)
theorem groupStats_347_111_55 : statsWU 347 111 55 = (933660, 187050136, 67237352, 44377931780) :=
  statsWU_of_cached (by decide) baseStats_111_55 plateStats_111_55 (by decide +kernel)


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

def baseRank_111_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData166
def tailRank_111_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData66
theorem rank_eq_111_56 : buildWUTables 111 56 = (baseRank_111_56, tailRank_111_56) := by decide +kernel
private theorem baseStats_111_56 : tailBase 111 56 = (177156, 13810720, 11382140, 1165162460) := by decide +kernel
private theorem plateStats_111_56 : tailPlate 111 56 = (3192, 235676) := by decide +kernel
theorem groupStats_325_111_56 : statsWU 325 111 56 = (863436, 163419760, 62052480, 36423483740) :=
  statsWU_of_cached (by decide) baseStats_111_56 plateStats_111_56 (by decide +kernel)
theorem groupStats_326_111_56 : statsWU 326 111 56 = (866628, 164460352, 62288156, 36762716732) :=
  statsWU_of_cached (by decide) baseStats_111_56 plateStats_111_56 (by decide +kernel)
theorem groupStats_327_111_56 : statsWU 327 111 56 = (869820, 165504136, 62523832, 37104034100) :=
  statsWU_of_cached (by decide) baseStats_111_56 plateStats_111_56 (by decide +kernel)
theorem groupStats_328_111_56 : statsWU 328 111 56 = (873012, 166551112, 62759508, 37447442228) :=
  statsWU_of_cached (by decide) baseStats_111_56 plateStats_111_56 (by decide +kernel)
theorem groupStats_329_111_56 : statsWU 329 111 56 = (876204, 167601280, 62995184, 37792947500) :=
  statsWU_of_cached (by decide) baseStats_111_56 plateStats_111_56 (by decide +kernel)
theorem groupStats_330_111_56 : statsWU 330 111 56 = (879396, 168654640, 63230860, 38140556300) :=
  statsWU_of_cached (by decide) baseStats_111_56 plateStats_111_56 (by decide +kernel)
theorem groupStats_331_111_56 : statsWU 331 111 56 = (882588, 169711192, 63466536, 38490275012) :=
  statsWU_of_cached (by decide) baseStats_111_56 plateStats_111_56 (by decide +kernel)
theorem groupStats_332_111_56 : statsWU 332 111 56 = (885780, 170770936, 63702212, 38842110020) :=
  statsWU_of_cached (by decide) baseStats_111_56 plateStats_111_56 (by decide +kernel)
theorem groupStats_346_111_56 : statsWU 346 111 56 = (930468, 185942512, 67001676, 43993586252) :=
  statsWU_of_cached (by decide) baseStats_111_56 plateStats_111_56 (by decide +kernel)
theorem groupStats_347_111_56 : statsWU 347 111 56 = (933660, 187050136, 67237352, 44377931780) :=
  statsWU_of_cached (by decide) baseStats_111_56 plateStats_111_56 (by decide +kernel)

def baseRank_111_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData166
def tailRank_111_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData66
theorem rank_eq_111_57 : buildWUTables 111 57 = (baseRank_111_57, tailRank_111_57) := by decide +kernel
private theorem baseStats_111_57 : tailBase 111 57 = (177156, 13810720, 11382140, 1165162460) := by decide +kernel
private theorem plateStats_111_57 : tailPlate 111 57 = (3192, 235676) := by decide +kernel
theorem groupStats_325_111_57 : statsWU 325 111 57 = (863436, 163419760, 62052480, 36423483740) :=
  statsWU_of_cached (by decide) baseStats_111_57 plateStats_111_57 (by decide +kernel)
theorem groupStats_326_111_57 : statsWU 326 111 57 = (866628, 164460352, 62288156, 36762716732) :=
  statsWU_of_cached (by decide) baseStats_111_57 plateStats_111_57 (by decide +kernel)
theorem groupStats_327_111_57 : statsWU 327 111 57 = (869820, 165504136, 62523832, 37104034100) :=
  statsWU_of_cached (by decide) baseStats_111_57 plateStats_111_57 (by decide +kernel)
theorem groupStats_328_111_57 : statsWU 328 111 57 = (873012, 166551112, 62759508, 37447442228) :=
  statsWU_of_cached (by decide) baseStats_111_57 plateStats_111_57 (by decide +kernel)
theorem groupStats_329_111_57 : statsWU 329 111 57 = (876204, 167601280, 62995184, 37792947500) :=
  statsWU_of_cached (by decide) baseStats_111_57 plateStats_111_57 (by decide +kernel)
theorem groupStats_330_111_57 : statsWU 330 111 57 = (879396, 168654640, 63230860, 38140556300) :=
  statsWU_of_cached (by decide) baseStats_111_57 plateStats_111_57 (by decide +kernel)
theorem groupStats_331_111_57 : statsWU 331 111 57 = (882588, 169711192, 63466536, 38490275012) :=
  statsWU_of_cached (by decide) baseStats_111_57 plateStats_111_57 (by decide +kernel)
theorem groupStats_332_111_57 : statsWU 332 111 57 = (885780, 170770936, 63702212, 38842110020) :=
  statsWU_of_cached (by decide) baseStats_111_57 plateStats_111_57 (by decide +kernel)
theorem groupStats_346_111_57 : statsWU 346 111 57 = (930468, 185942512, 67001676, 43993586252) :=
  statsWU_of_cached (by decide) baseStats_111_57 plateStats_111_57 (by decide +kernel)
theorem groupStats_347_111_57 : statsWU 347 111 57 = (933660, 187050136, 67237352, 44377931780) :=
  statsWU_of_cached (by decide) baseStats_111_57 plateStats_111_57 (by decide +kernel)

def baseRank_111_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData166
def tailRank_111_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData66
theorem rank_eq_111_58 : buildWUTables 111 58 = (baseRank_111_58, tailRank_111_58) := by decide +kernel
private theorem baseStats_111_58 : tailBase 111 58 = (177156, 13810720, 11382140, 1165162460) := by decide +kernel
private theorem plateStats_111_58 : tailPlate 111 58 = (3192, 235676) := by decide +kernel
theorem groupStats_325_111_58 : statsWU 325 111 58 = (863436, 163419760, 62052480, 36423483740) :=
  statsWU_of_cached (by decide) baseStats_111_58 plateStats_111_58 (by decide +kernel)
theorem groupStats_326_111_58 : statsWU 326 111 58 = (866628, 164460352, 62288156, 36762716732) :=
  statsWU_of_cached (by decide) baseStats_111_58 plateStats_111_58 (by decide +kernel)
theorem groupStats_327_111_58 : statsWU 327 111 58 = (869820, 165504136, 62523832, 37104034100) :=
  statsWU_of_cached (by decide) baseStats_111_58 plateStats_111_58 (by decide +kernel)
theorem groupStats_328_111_58 : statsWU 328 111 58 = (873012, 166551112, 62759508, 37447442228) :=
  statsWU_of_cached (by decide) baseStats_111_58 plateStats_111_58 (by decide +kernel)
theorem groupStats_329_111_58 : statsWU 329 111 58 = (876204, 167601280, 62995184, 37792947500) :=
  statsWU_of_cached (by decide) baseStats_111_58 plateStats_111_58 (by decide +kernel)
theorem groupStats_330_111_58 : statsWU 330 111 58 = (879396, 168654640, 63230860, 38140556300) :=
  statsWU_of_cached (by decide) baseStats_111_58 plateStats_111_58 (by decide +kernel)
theorem groupStats_331_111_58 : statsWU 331 111 58 = (882588, 169711192, 63466536, 38490275012) :=
  statsWU_of_cached (by decide) baseStats_111_58 plateStats_111_58 (by decide +kernel)
theorem groupStats_332_111_58 : statsWU 332 111 58 = (885780, 170770936, 63702212, 38842110020) :=
  statsWU_of_cached (by decide) baseStats_111_58 plateStats_111_58 (by decide +kernel)
theorem groupStats_346_111_58 : statsWU 346 111 58 = (930468, 185942512, 67001676, 43993586252) :=
  statsWU_of_cached (by decide) baseStats_111_58 plateStats_111_58 (by decide +kernel)
theorem groupStats_347_111_58 : statsWU 347 111 58 = (933660, 187050136, 67237352, 44377931780) :=
  statsWU_of_cached (by decide) baseStats_111_58 plateStats_111_58 (by decide +kernel)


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

def baseRank_112_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData167
def tailRank_112_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData63
theorem rank_eq_112_54 : buildWUTables 112 54 = (baseRank_112_54, tailRank_112_54) := by decide +kernel
private theorem baseStats_112_54 : tailBase 112 54 = (181720, 14294225, 11771650, 1216858775) := by decide +kernel
private theorem plateStats_112_54 : tailPlate 112 54 = (3245, 241615) := by decide +kernel
theorem groupStats_319_112_54 : statsWU 319 112 54 = (856680, 159748105, 62027570, 34995569455) :=
  statsWU_of_cached (by decide) baseStats_112_54 plateStats_112_54 (by decide +kernel)
theorem groupStats_322_112_54 : statsWU 322 112 54 = (866415, 162873040, 62752415, 35998680080) :=
  statsWU_of_cached (by decide) baseStats_112_54 plateStats_112_54 (by decide +kernel)
theorem groupStats_323_112_54 : statsWU 323 112 54 = (869660, 163921175, 62994030, 36337227685) :=
  statsWU_of_cached (by decide) baseStats_112_54 plateStats_112_54 (by decide +kernel)
theorem groupStats_324_112_54 : statsWU 324 112 54 = (872905, 164972555, 63235645, 36677874805) :=
  statsWU_of_cached (by decide) baseStats_112_54 plateStats_112_54 (by decide +kernel)
theorem groupStats_325_112_54 : statsWU 325 112 54 = (876150, 166027180, 63477260, 37020627930) :=
  statsWU_of_cached (by decide) baseStats_112_54 plateStats_112_54 (by decide +kernel)
theorem groupStats_326_112_54 : statsWU 326 112 54 = (879395, 167085050, 63718875, 37365493550) :=
  statsWU_of_cached (by decide) baseStats_112_54 plateStats_112_54 (by decide +kernel)
theorem groupStats_329_112_54 : statsWU 329 112 54 = (889130, 170278130, 64443720, 38412830280) :=
  statsWU_of_cached (by decide) baseStats_112_54 plateStats_112_54 (by decide +kernel)
theorem groupStats_342_112_54 : statsWU 342 112 54 = (931315, 184452290, 67584715, 43175938630) :=
  statsWU_of_cached (by decide) baseStats_112_54 plateStats_112_54 (by decide +kernel)
theorem groupStats_343_112_54 : statsWU 343 112 54 = (934560, 185565325, 67826330, 43557709635) :=
  statsWU_of_cached (by decide) baseStats_112_54 plateStats_112_54 (by decide +kernel)
theorem groupStats_377_112_54 : statsWU 377 112 54 = (1044890, 225339290, 76041240, 57906843280) :=
  statsWU_of_cached (by decide) baseStats_112_54 plateStats_112_54 (by decide +kernel)

def baseRank_112_55 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData168
def tailRank_112_55 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData67
theorem rank_eq_112_55 : buildWUTables 112 55 = (baseRank_112_55, tailRank_112_55) := by decide +kernel
private theorem baseStats_112_55 : tailBase 112 55 = (181888, 14308252, 11790296, 1218073892) := by decide +kernel
private theorem plateStats_112_55 : tailPlate 112 55 = (3248, 241948) := by decide +kernel
theorem groupStats_319_112_55 : statsWU 319 112 55 = (857472, 159896604, 62115480, 35028012964) :=
  statsWU_of_cached (by decide) baseStats_112_55 plateStats_112_55 (by decide +kernel)
theorem groupStats_321_112_55 : statsWU 321 112 55 = (863968, 161978572, 62599376, 35695285332) :=
  statsWU_of_cached (by decide) baseStats_112_55 plateStats_112_55 (by decide +kernel)
theorem groupStats_322_112_55 : statsWU 322 112 55 = (867216, 163024428, 62841324, 36032050964) :=
  statsWU_of_cached (by decide) baseStats_112_55 plateStats_112_55 (by decide +kernel)
theorem groupStats_323_112_55 : statsWU 323 112 55 = (870464, 164073532, 63083272, 36370911556) :=
  statsWU_of_cached (by decide) baseStats_112_55 plateStats_112_55 (by decide +kernel)
theorem groupStats_324_112_55 : statsWU 324 112 55 = (873712, 165125884, 63325220, 36711873604) :=
  statsWU_of_cached (by decide) baseStats_112_55 plateStats_112_55 (by decide +kernel)
theorem groupStats_325_112_55 : statsWU 325 112 55 = (876960, 166181484, 63567168, 37054943604) :=
  statsWU_of_cached (by decide) baseStats_112_55 plateStats_112_55 (by decide +kernel)
theorem groupStats_341_112_55 : statsWU 341 112 55 = (928928, 183512812, 67438336, 42836045812) :=
  statsWU_of_cached (by decide) baseStats_112_55 plateStats_112_55 (by decide +kernel)
theorem groupStats_342_112_55 : statsWU 342 112 55 = (932176, 184623628, 67680284, 43215944884) :=
  statsWU_of_cached (by decide) baseStats_112_55 plateStats_112_55 (by decide +kernel)
theorem groupStats_343_112_55 : statsWU 343 112 55 = (935424, 185737692, 67922232, 43598068836) :=
  statsWU_of_cached (by decide) baseStats_112_55 plateStats_112_55 (by decide +kernel)

def baseRank_112_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData169
def tailRank_112_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData70
theorem rank_eq_112_56 : buildWUTables 112 56 = (baseRank_112_56, tailRank_112_56) := by decide +kernel
private theorem baseStats_112_56 : tailBase 112 56 = (181944, 14312928, 11796568, 1218478968) := by decide +kernel
private theorem plateStats_112_56 : tailPlate 112 56 = (3249, 242060) := by decide +kernel
theorem groupStats_319_112_56 : statsWU 319 112 56 = (857736, 159946104, 62145048, 35038827504) :=
  statsWU_of_cached (by decide) baseStats_112_56 plateStats_112_56 (by decide +kernel)
theorem groupStats_321_112_56 : statsWU 321 112 56 = (864234, 162028713, 62629168, 35706305313) :=
  statsWU_of_cached (by decide) baseStats_112_56 plateStats_112_56 (by decide +kernel)
theorem groupStats_322_112_56 : statsWU 322 112 56 = (867483, 163074891, 62871228, 36043174629) :=
  statsWU_of_cached (by decide) baseStats_112_56 plateStats_112_56 (by decide +kernel)
theorem groupStats_323_112_56 : statsWU 323 112 56 = (870732, 164124318, 63113288, 36382139550) :=
  statsWU_of_cached (by decide) baseStats_112_56 plateStats_112_56 (by decide +kernel)
theorem groupStats_324_112_56 : statsWU 324 112 56 = (873981, 165176994, 63355348, 36723206574) :=
  statsWU_of_cached (by decide) baseStats_112_56 plateStats_112_56 (by decide +kernel)
theorem groupStats_325_112_56 : statsWU 325 112 56 = (877230, 166232919, 63597408, 37066382199) :=
  statsWU_of_cached (by decide) baseStats_112_56 plateStats_112_56 (by decide +kernel)
theorem groupStats_327_112_56 : statsWU 327 112 56 = (883728, 168354516, 64081528, 37759085244) :=
  statsWU_of_cached (by decide) baseStats_112_56 plateStats_112_56 (by decide +kernel)
theorem groupStats_341_112_56 : statsWU 341 112 56 = (929214, 183569583, 67470368, 42849264303) :=
  statsWU_of_cached (by decide) baseStats_112_56 plateStats_112_56 (by decide +kernel)
theorem groupStats_342_112_56 : statsWU 342 112 56 = (932463, 184680741, 67712428, 43229280339) :=
  statsWU_of_cached (by decide) baseStats_112_56 plateStats_112_56 (by decide +kernel)


end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece7
