import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorRankGroup8
import ProximityPrize.SubmissionLower.Anchor25QCertTypes

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

abbrev yB_u2 := baseRank_71_31
abbrev yT_u2 := tailRank_71_31
theorem hyWU_2 : buildWUTables 71 31 = (yB_u2, yT_u2) := rank_eq_71_31

abbrev yB_u5 := baseRank_92_39
abbrev yT_u5 := tailRank_92_39
theorem hyWU_5 : buildWUTables 92 39 = (yB_u5, yT_u5) := rank_eq_92_39

abbrev yB_u8 := baseRank_88_43
abbrev yT_u8 := tailRank_88_43
theorem hyWU_8 : buildWUTables 88 43 = (yB_u8, yT_u8) := rank_eq_88_43

abbrev yB_u11 := baseRank_107_49
abbrev yT_u11 := tailRank_107_49
theorem hyWU_11 : buildWUTables 107 49 = (yB_u11, yT_u11) := rank_eq_107_49

abbrev yB_u14 := baseRank_88_40
abbrev yT_u14 := tailRank_88_40
theorem hyWU_14 : buildWUTables 88 40 = (yB_u14, yT_u14) := rank_eq_88_40

abbrev yB_u17 := baseRank_151_67
abbrev yT_u17 := tailRank_151_67
theorem hyWU_17 : buildWUTables 151 67 = (yB_u17, yT_u17) := rank_eq_151_67

abbrev yB_u20 := baseRank_216_96
abbrev yT_u20 := tailRank_216_96
theorem hyWU_20 : buildWUTables 216 96 = (yB_u20, yT_u20) := rank_eq_216_96

abbrev yB_u23 := baseRank_110_51
abbrev yT_u23 := tailRank_110_51
theorem hyWU_23 : buildWUTables 110 51 = (yB_u23, yT_u23) := rank_eq_110_51

abbrev yB_u26 := baseRank_148_68
abbrev yT_u26 := tailRank_148_68
theorem hyWU_26 : buildWUTables 148 68 = (yB_u26, yT_u26) := rank_eq_148_68

abbrev yB_u29 := baseRank_168_82
abbrev yT_u29 := tailRank_168_82
theorem hyWU_29 : buildWUTables 168 82 = (yB_u29, yT_u29) := rank_eq_168_82

abbrev yB_u32 := baseRank_298_137
abbrev yT_u32 := tailRank_298_137
theorem hyWU_32 : buildWUTables 298 137 = (yB_u32, yT_u32) := rank_eq_298_137

end Koala7000.Anchor25QCert
