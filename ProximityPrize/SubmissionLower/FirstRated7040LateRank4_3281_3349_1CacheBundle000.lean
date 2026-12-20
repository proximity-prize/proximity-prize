import ProximityPrize.SubmissionLower.FirstRated7040LateRank4_3201_3280_1CacheBundle000
import ProximityPrize.SubmissionLower.AnchorStatsTail7034
import ProximityPrize.SubmissionLower.PackedRankData7040Part003
import ProximityPrize.SubmissionLower.PackedRankData7040Part001
import ProximityPrize.SubmissionLower.PackedRankData7040Part002

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateRank4_3281_3349_1

open BTree renaming node → n, leaf → l
private abbrev q0 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_118_62 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData186
def tailRank_118_62 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData89
theorem rank_eq_118_62 : buildWUTables 118 62 = (baseRank_118_62, tailRank_118_62) := by decide +kernel
private theorem baseStats_118_62 : tailBase 118 62 = (212400, 17611500, 14514590, 1580096700) := by decide +kernel
private theorem plateStats_118_62 : tailPlate 118 62 = (3600, 282610) := by decide +kernel
theorem groupStats_379_118_62 : statsWU 379 118 62 = (1155600, 251996700, 88558410, 65220158700) :=
  statsWU_of_cached (by decide) baseStats_118_62 plateStats_118_62 (by decide +kernel)


end Koala7000.Anchor25QCert.LateRank4_3281_3349_1

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateRank4_3281_3349_1

open BTree renaming node → n, leaf → l
private abbrev q1 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_122_63 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData199
def tailRank_122_63 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData101
theorem rank_eq_122_63 : buildWUTables 122 63 = (baseRank_122_63, tailRank_122_63) := by decide +kernel
private theorem baseStats_122_63 : tailBase 122 63 = (234484, 20107003, 16570833, 1865496083) := by decide +kernel
private theorem plateStats_122_63 : tailPlate 122 63 = (3844, 312015) := by decide +kernel
theorem groupStats_390_122_63 : statsWU 390 122 63 = (1268520, 284820219, 100502868, 75867316459) :=
  statsWU_of_cached (by decide) baseStats_122_63 plateStats_122_63 (by decide +kernel)


end Koala7000.Anchor25QCert.LateRank4_3281_3349_1

end BundlePiece1
