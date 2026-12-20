import ProximityPrize.SubmissionLower.MiddleHighRegularCache7045Bundle003
import ProximityPrize.SubmissionLower.AnchorStatsTail7034
import ProximityPrize.SubmissionLower.PackedRankData7040Part004
import ProximityPrize.SubmissionLower.PackedRankData7040Part002

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev quad (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_166_83 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData669
def tailRank_166_83 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData355
theorem rank_eq_166_83 : buildWUTables 166 83 = (baseRank_166_83, tailRank_166_83) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_166_83
theorem groupStats_530_166_83 : statsWU 530 166 83 = (3161088, 964725132, 341009816, 349145230140) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_530_166_83


end Koala7000.Anchor25QCert.UpperRegularCache7045
