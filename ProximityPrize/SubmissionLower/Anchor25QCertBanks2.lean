import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup36
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup41
import ProximityPrize.SubmissionLower.AnchorRankGroup42
import ProximityPrize.SubmissionLower.AnchorRankGroup46
import ProximityPrize.SubmissionLower.Anchor25QCertTypes

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

abbrev yB_u2 := baseRank_93_43
abbrev yT_u2 := tailRank_93_43
theorem hyWU_2 : buildWUTables 93 43 = (yB_u2, yT_u2) := rank_eq_93_43

abbrev yB_u5 := baseRank_70_34
abbrev yT_u5 := tailRank_70_34
theorem hyWU_5 : buildWUTables 70 34 = (yB_u5, yT_u5) := rank_eq_70_34

abbrev yB_u8 := baseRank_80_36
abbrev yT_u8 := tailRank_80_36
theorem hyWU_8 : buildWUTables 80 36 = (yB_u8, yT_u8) := rank_eq_80_36

abbrev yB_u11 := baseRank_88_43
abbrev yT_u11 := tailRank_88_43
theorem hyWU_11 : buildWUTables 88 43 = (yB_u11, yT_u11) := rank_eq_88_43

abbrev yB_u14 := baseRank_79_36
abbrev yT_u14 := tailRank_79_36
theorem hyWU_14 : buildWUTables 79 36 = (yB_u14, yT_u14) := rank_eq_79_36

abbrev yB_u17 := baseRank_68_31
abbrev yT_u17 := tailRank_68_31
theorem hyWU_17 : buildWUTables 68 31 = (yB_u17, yT_u17) := rank_eq_68_31

abbrev yB_u20 := baseRank_74_34
abbrev yT_u20 := tailRank_74_34
theorem hyWU_20 : buildWUTables 74 34 = (yB_u20, yT_u20) := rank_eq_74_34

abbrev yB_u23 := baseRank_79_39
abbrev yT_u23 := tailRank_79_39
theorem hyWU_23 : buildWUTables 79 39 = (yB_u23, yT_u23) := rank_eq_79_39

abbrev yB_u26 := baseRank_104_50
abbrev yT_u26 := tailRank_104_50
theorem hyWU_26 : buildWUTables 104 50 = (yB_u26, yT_u26) := rank_eq_104_50

abbrev yB_u29 := baseRank_100_48
abbrev yT_u29 := tailRank_100_48
theorem hyWU_29 : buildWUTables 100 48 = (yB_u29, yT_u29) := rank_eq_100_48

abbrev yB_u32 := baseRank_85_40
abbrev yT_u32 := tailRank_85_40
theorem hyWU_32 : buildWUTables 85 40 = (yB_u32, yT_u32) := rank_eq_85_40

abbrev yB_u35 := baseRank_118_57
abbrev yT_u35 := tailRank_118_57
theorem hyWU_35 : buildWUTables 118 57 = (yB_u35, yT_u35) := rank_eq_118_57

end Koala7000.Anchor25QCert
