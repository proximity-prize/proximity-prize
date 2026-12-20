import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle008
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

def baseRank_109_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData161
def tailRank_109_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData60
theorem rank_eq_109_58 : buildWUTables 109 58 = (baseRank_109_58, tailRank_109_58) := by decide +kernel
private theorem baseStats_109_58 : tailBase 109 58 = (167860, 12848220, 10589040, 1064309400) := by decide +kernel
private theorem plateStats_109_58 : tailPlate 109 58 = (3080, 223300) := by decide +kernel
theorem groupStats_336_109_58 : statsWU 336 109 58 = (870100, 169096620, 61501440, 38871623560) :=
  statsWU_of_cached (by decide) baseStats_109_58 plateStats_109_58 (by decide +kernel)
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
theorem groupStats_350_110_53 : statsWU 350 110 53 = (927072, 186912801, 66152250, 44695229229) :=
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
theorem groupStats_350_110_54 : statsWU 350 110 54 = (927960, 187092620, 66249040, 44738126180) :=
  statsWU_of_cached (by decide) baseStats_110_54 plateStats_110_54 (by decide +kernel)
theorem groupStats_351_110_54 : statsWU 351 110 54 = (931095, 188193005, 66478390, 45124361315) :=
  statsWU_of_cached (by decide) baseStats_110_54 plateStats_110_54 (by decide +kernel)
theorem groupStats_352_110_54 : statsWU 352 110 54 = (934230, 189296525, 66707740, 45512800355) :=
  statsWU_of_cached (by decide) baseStats_110_54 plateStats_110_54 (by decide +kernel)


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
theorem groupStats_350_110_55 : statsWU 350 110 55 = (928256, 187152560, 66281600, 44752425200) :=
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
theorem groupStats_350_110_56 : statsWU 350 110 56 = (928256, 187152560, 66281600, 44752425200) :=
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
theorem groupStats_350_110_57 : statsWU 350 110 57 = (928256, 187152560, 66281600, 44752425200) :=
  statsWU_of_cached (by decide) baseStats_110_57 plateStats_110_57 (by decide +kernel)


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
theorem groupStats_345_111_54 : statsWU 345 111 54 = (926695, 184721735, 66701800, 43584068825) :=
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
theorem groupStats_345_111_55 : statsWU 345 111 55 = (927276, 184838080, 66766000, 43611452780) :=
  statsWU_of_cached (by decide) baseStats_111_55 plateStats_111_55 (by decide +kernel)
theorem groupStats_346_111_55 : statsWU 346 111 55 = (930468, 185942512, 67001676, 43993586252) :=
  statsWU_of_cached (by decide) baseStats_111_55 plateStats_111_55 (by decide +kernel)
theorem groupStats_347_111_55 : statsWU 347 111 55 = (933660, 187050136, 67237352, 44377931780) :=
  statsWU_of_cached (by decide) baseStats_111_55 plateStats_111_55 (by decide +kernel)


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
theorem groupStats_345_111_56 : statsWU 345 111 56 = (927276, 184838080, 66766000, 43611452780) :=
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
theorem groupStats_345_111_57 : statsWU 345 111 57 = (927276, 184838080, 66766000, 43611452780) :=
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
theorem groupStats_345_111_58 : statsWU 345 111 58 = (927276, 184838080, 66766000, 43611452780) :=
  statsWU_of_cached (by decide) baseStats_111_58 plateStats_111_58 (by decide +kernel)
theorem groupStats_346_111_58 : statsWU 346 111 58 = (930468, 185942512, 67001676, 43993586252) :=
  statsWU_of_cached (by decide) baseStats_111_58 plateStats_111_58 (by decide +kernel)
theorem groupStats_347_111_58 : statsWU 347 111 58 = (933660, 187050136, 67237352, 44377931780) :=
  statsWU_of_cached (by decide) baseStats_111_58 plateStats_111_58 (by decide +kernel)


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

def baseRank_112_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData167
def tailRank_112_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData63
theorem rank_eq_112_54 : buildWUTables 112 54 = (baseRank_112_54, tailRank_112_54) := by decide +kernel
private theorem baseStats_112_54 : tailBase 112 54 = (181720, 14294225, 11771650, 1216858775) := by decide +kernel
private theorem plateStats_112_54 : tailPlate 112 54 = (3245, 241615) := by decide +kernel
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
theorem groupStats_327_112_54 : statsWU 327 112 54 = (882640, 168146165, 63960490, 37712478155) :=
  statsWU_of_cached (by decide) baseStats_112_54 plateStats_112_54 (by decide +kernel)
theorem groupStats_328_112_54 : statsWU 328 112 54 = (885885, 169210525, 64202105, 38061588235) :=
  statsWU_of_cached (by decide) baseStats_112_54 plateStats_112_54 (by decide +kernel)
theorem groupStats_329_112_54 : statsWU 329 112 54 = (889130, 170278130, 64443720, 38412830280) :=
  statsWU_of_cached (by decide) baseStats_112_54 plateStats_112_54 (by decide +kernel)
theorem groupStats_341_112_54 : statsWU 341 112 54 = (928070, 183342500, 67343100, 42796390450) :=
  statsWU_of_cached (by decide) baseStats_112_54 plateStats_112_54 (by decide +kernel)
theorem groupStats_342_112_54 : statsWU 342 112 54 = (931315, 184452290, 67584715, 43175938630) :=
  statsWU_of_cached (by decide) baseStats_112_54 plateStats_112_54 (by decide +kernel)
theorem groupStats_343_112_54 : statsWU 343 112 54 = (934560, 185565325, 67826330, 43557709635) :=
  statsWU_of_cached (by decide) baseStats_112_54 plateStats_112_54 (by decide +kernel)
theorem groupStats_352_112_54 : statsWU 352 112 54 = (963765, 195728665, 70000865, 47094746655) :=
  statsWU_of_cached (by decide) baseStats_112_54 plateStats_112_54 (by decide +kernel)
theorem groupStats_377_112_54 : statsWU 377 112 54 = (1044890, 225339290, 76041240, 57906843280) :=
  statsWU_of_cached (by decide) baseStats_112_54 plateStats_112_54 (by decide +kernel)

def baseRank_112_55 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData168
def tailRank_112_55 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData67
theorem rank_eq_112_55 : buildWUTables 112 55 = (baseRank_112_55, tailRank_112_55) := by decide +kernel
private theorem baseStats_112_55 : tailBase 112 55 = (181888, 14308252, 11790296, 1218073892) := by decide +kernel
private theorem plateStats_112_55 : tailPlate 112 55 = (3248, 241948) := by decide +kernel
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
theorem groupStats_327_112_55 : statsWU 327 112 55 = (883456, 168302428, 64051064, 37747433444) :=
  statsWU_of_cached (by decide) baseStats_112_55 plateStats_112_55 (by decide +kernel)
theorem groupStats_341_112_55 : statsWU 341 112 55 = (928928, 183512812, 67438336, 42836045812) :=
  statsWU_of_cached (by decide) baseStats_112_55 plateStats_112_55 (by decide +kernel)
theorem groupStats_342_112_55 : statsWU 342 112 55 = (932176, 184623628, 67680284, 43215944884) :=
  statsWU_of_cached (by decide) baseStats_112_55 plateStats_112_55 (by decide +kernel)

def baseRank_112_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData169
def tailRank_112_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData70
theorem rank_eq_112_56 : buildWUTables 112 56 = (baseRank_112_56, tailRank_112_56) := by decide +kernel
private theorem baseStats_112_56 : tailBase 112 56 = (181944, 14312928, 11796568, 1218478968) := by decide +kernel
private theorem plateStats_112_56 : tailPlate 112 56 = (3249, 242060) := by decide +kernel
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
theorem groupStats_329_112_56 : statsWU 329 112 56 = (890226, 170489109, 64565648, 38460300669) :=
  statsWU_of_cached (by decide) baseStats_112_56 plateStats_112_56 (by decide +kernel)
theorem groupStats_341_112_56 : statsWU 341 112 56 = (929214, 183569583, 67470368, 42849264303) :=
  statsWU_of_cached (by decide) baseStats_112_56 plateStats_112_56 (by decide +kernel)
theorem groupStats_342_112_56 : statsWU 342 112 56 = (932463, 184680741, 67712428, 43229280339) :=
  statsWU_of_cached (by decide) baseStats_112_56 plateStats_112_56 (by decide +kernel)
theorem groupStats_351_112_56 : statsWU 351 112 56 = (961704, 194827368, 69890968, 46750354848) :=
  statsWU_of_cached (by decide) baseStats_112_56 plateStats_112_56 (by decide +kernel)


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
theorem groupStats_329_112_57 : statsWU 329 112 57 = (890226, 170489109, 64565648, 38460300669) :=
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
theorem groupStats_329_112_58 : statsWU 329 112 58 = (890226, 170489109, 64565648, 38460300669) :=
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
theorem groupStats_339_113_55 : statsWU 339 113 55 = (936684, 184318596, 68564916, 42800630544) :=
  statsWU_of_cached (by decide) baseStats_113_55 plateStats_113_55 (by decide +kernel)
theorem groupStats_347_113_55 : statsWU 347 113 55 = (963116, 193397988, 70551124, 45919540464) :=
  statsWU_of_cached (by decide) baseStats_113_55 plateStats_113_55 (by decide +kernel)
theorem groupStats_355_113_55 : statsWU 355 113 55 = (989548, 202688836, 72537332, 49185412304) :=
  statsWU_of_cached (by decide) baseStats_113_55 plateStats_113_55 (by decide +kernel)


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
theorem groupStats_339_113_56 : statsWU 339 113 56 = (937251, 184430720, 68628703, 42826600628) :=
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
theorem groupStats_339_113_57 : statsWU 339 113 57 = (937251, 184430720, 68628703, 42826600628) :=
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
theorem groupStats_339_113_58 : statsWU 339 113 58 = (937251, 184430720, 68628703, 42826600628) :=
  statsWU_of_cached (by decide) baseStats_113_58 plateStats_113_58 (by decide +kernel)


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
theorem groupStats_351_114_55 : statsWU 351 114 55 = (991200, 201262040, 73239180, 48331429720) :=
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
theorem groupStats_336_114_56 : statsWU 336 114 56 = (941640, 184089499, 69514198, 42404276627) :=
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
theorem groupStats_336_114_57 : statsWU 336 114 57 = (941920, 184144519, 69546118, 42416917367) :=
  statsWU_of_cached (by decide) baseStats_114_57 plateStats_114_57 (by decide +kernel)
theorem groupStats_350_114_57 : statsWU 350 114 57 = (989016, 200321995, 73117700, 47974645683) :=
  statsWU_of_cached (by decide) baseStats_114_57 plateStats_114_57 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularHigh7040

end BundlePiece7
