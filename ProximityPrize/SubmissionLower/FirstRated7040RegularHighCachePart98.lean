import ProximityPrize.SubmissionLower.AnchorStatsTail7034
import ProximityPrize.SubmissionLower.PackedRankData7040Part004
import ProximityPrize.SubmissionLower.PackedRankData7040Part002

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularHigh7040

open BTree renaming node → n, leaf → l
private abbrev quad (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_127_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData208
def tailRank_127_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData106
theorem rank_eq_127_61 : buildWUTables 127 61 = (baseRank_127_61, tailRank_127_61) := by decide +kernel
private theorem baseStats_127_61 : tailBase 127 61 = (263779, 23551103, 19389663, 2275019103) := by decide +kernel
private theorem plateStats_127_61 : tailPlate 127 61 = (4154, 350765) := by decide +kernel
theorem groupStats_372_127_61 : statsWU 372 127 61 = (1285663, 278511161, 105677853, 71040829429) :=
  statsWU_of_cached (by decide) baseStats_127_61 plateStats_127_61 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularHigh7040
