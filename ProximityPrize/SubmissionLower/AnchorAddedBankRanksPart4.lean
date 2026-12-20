import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankKernel

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l
private abbrev quad (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def addedBase_38 : BTree Nat := baseRank_107_49
def addedTail_38 : BTree Nat := tailRank_107_49
theorem addedRank_38 : buildWUTables 107 49 = (addedBase_38, addedTail_38) := rank_eq_107_49
theorem addedStats_38 : statsWU 304 107 49 = (741925, 131884175, 51162825, 27538401925) := groupStats_304_107_49

end Koala7000.Anchor25QCert
