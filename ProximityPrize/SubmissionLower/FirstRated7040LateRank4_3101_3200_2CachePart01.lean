import ProximityPrize.SubmissionLower.AnchorStatsTail7034
import ProximityPrize.SubmissionLower.PackedRankData7040Part003
import ProximityPrize.SubmissionLower.PackedRankData7040Part001

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateRank4_3101_3200_2

open BTree renaming node → n, leaf → l
private abbrev quad (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_118_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData183
def tailRank_118_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData64
theorem rank_eq_118_54 : buildWUTables 118 54 = (baseRank_118_54, tailRank_118_54) := by decide +kernel
private theorem baseStats_118_54 : tailBase 118 54 = (210925, 17481750, 14344770, 1568252400) := by decide +kernel
private theorem plateStats_118_54 : tailPlate 118 54 = (3575, 279730) := by decide +kernel
theorem groupStats_373_118_54 : statsWU 373 118 54 = (1126125, 242163350, 85955650, 61725721200) :=
  statsWU_of_cached (by decide) baseStats_118_54 plateStats_118_54 (by decide +kernel)

def baseRank_122_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData196
def tailRank_122_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData76
theorem rank_eq_122_56 : buildWUTables 122 56 = (baseRank_122_56, tailRank_122_56) := by decide +kernel
private theorem baseStats_122_56 : tailBase 122 56 = (232959, 19968278, 16389153, 1852400858) := by decide +kernel
private theorem plateStats_122_56 : tailPlate 122 56 = (3819, 309035) := by decide +kernel
theorem groupStats_384_122_56 : statsWU 384 122 56 = (1237356, 274080719, 97665358, 71932192739) :=
  statsWU_of_cached (by decide) baseStats_122_56 plateStats_122_56 (by decide +kernel)


end Koala7000.Anchor25QCert.LateRank4_3101_3200_2
