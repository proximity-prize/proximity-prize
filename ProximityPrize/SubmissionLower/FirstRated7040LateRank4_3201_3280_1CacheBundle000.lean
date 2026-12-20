import ProximityPrize.SubmissionLower.FirstRated7040LateRank4_3101_3200_1CacheBundle000
import ProximityPrize.SubmissionLower.AnchorStatsTail7034
import ProximityPrize.SubmissionLower.PackedRankData7040Part003
import ProximityPrize.SubmissionLower.PackedRankData7040Part001

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateRank4_3201_3280_1

open BTree renaming node → n, leaf → l
private abbrev q0 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_118_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData185
def tailRank_118_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData85
theorem rank_eq_118_58 : buildWUTables 118 58 = (baseRank_118_58, tailRank_118_58) := by decide +kernel
private theorem baseStats_118_58 : tailBase 118 58 = (212341, 17606308, 14507628, 1579622694) := by decide +kernel
private theorem plateStats_118_58 : tailPlate 118 58 = (3599, 282492) := by decide +kernel
theorem groupStats_370_118_58 : statsWU 370 118 58 = (1122888, 239779776, 85978104, 60646806584) :=
  statsWU_of_cached (by decide) baseStats_118_58 plateStats_118_58 (by decide +kernel)


end Koala7000.Anchor25QCert.LateRank4_3201_3280_1

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateRank4_3201_3280_1

open BTree renaming node → n, leaf → l
private abbrev q1 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_122_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData197
def tailRank_122_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData93
theorem rank_eq_122_59 : buildWUTables 122 59 = (baseRank_122_59, tailRank_122_59) := by decide +kernel
private theorem baseStats_122_59 : tailBase 122 59 = (234240, 20084800, 16541250, 1863400000) := by decide +kernel
private theorem plateStats_122_59 : tailPlate 122 59 = (3840, 311530) := by decide +kernel
theorem groupStats_381_122_59 : statsWU 381 122 59 = (1232640, 271182400, 97539050, 70638683200) :=
  statsWU_of_cached (by decide) baseStats_122_59 plateStats_122_59 (by decide +kernel)


end Koala7000.Anchor25QCert.LateRank4_3201_3280_1

end BundlePiece1
