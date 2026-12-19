import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup7
import ProximityPrize.SubmissionLower.Anchor25QCertTypes

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

abbrev yB_u0 := baseRank_58_25
abbrev yT_u0 := tailRank_58_25
theorem hyWU_0 : buildWUTables 58 25 = (yB_u0, yT_u0) := rank_eq_58_25

abbrev yB_u3 := baseRank_78_42
abbrev yT_u3 := tailRank_78_42
theorem hyWU_3 : buildWUTables 78 42 = (yB_u3, yT_u3) := rank_eq_78_42

abbrev yB_u6 := baseRank_108_48
abbrev yT_u6 := tailRank_108_48
theorem hyWU_6 : buildWUTables 108 48 = (yB_u6, yT_u6) := rank_eq_108_48

abbrev yB_u9 := baseRank_104_49
abbrev yT_u9 := tailRank_104_49
theorem hyWU_9 : buildWUTables 104 49 = (yB_u9, yT_u9) := rank_eq_104_49

abbrev yB_u12 := baseRank_100_47
abbrev yT_u12 := tailRank_100_47
theorem hyWU_12 : buildWUTables 100 47 = (yB_u12, yT_u12) := rank_eq_100_47

abbrev yB_u15 := baseRank_113_49
abbrev yT_u15 := tailRank_113_49
theorem hyWU_15 : buildWUTables 113 49 = (yB_u15, yT_u15) := rank_eq_113_49

abbrev yB_u18 := baseRank_120_48
abbrev yT_u18 := tailRank_120_48
theorem hyWU_18 : buildWUTables 120 48 = (yB_u18, yT_u18) := rank_eq_120_48

abbrev yB_u21 := baseRank_264_120
abbrev yT_u21 := tailRank_264_120
theorem hyWU_21 : buildWUTables 264 120 = (yB_u21, yT_u21) := rank_eq_264_120

abbrev yB_u24 := baseRank_122_57
abbrev yT_u24 := tailRank_122_57
theorem hyWU_24 : buildWUTables 122 57 = (yB_u24, yT_u24) := rank_eq_122_57

abbrev yB_u27 := baseRank_280_134
abbrev yT_u27 := tailRank_280_134
theorem hyWU_27 : buildWUTables 280 134 = (yB_u27, yT_u27) := rank_eq_280_134

abbrev yB_u30 := baseRank_116_54
abbrev yT_u30 := tailRank_116_54
theorem hyWU_30 : buildWUTables 116 54 = (yB_u30, yT_u30) := rank_eq_116_54

abbrev yB_u33 := baseRank_151_74
abbrev yT_u33 := tailRank_151_74
theorem hyWU_33 : buildWUTables 151 74 = (yB_u33, yT_u33) := rank_eq_151_74

end Koala7000.Anchor25QCert
