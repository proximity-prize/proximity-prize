import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRankGroup6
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

abbrev yB_u1 := baseRank_68_28
abbrev yT_u1 := tailRank_68_28
theorem hyWU_1 : buildWUTables 68 28 = (yB_u1, yT_u1) := rank_eq_68_28

abbrev yB_u4 := baseRank_91_42
abbrev yT_u4 := tailRank_91_42
theorem hyWU_4 : buildWUTables 91 42 = (yB_u4, yT_u4) := rank_eq_91_42

abbrev yB_u7 := baseRank_121_54
abbrev yT_u7 := tailRank_121_54
theorem hyWU_7 : buildWUTables 121 54 = (yB_u7, yT_u7) := rank_eq_121_54

abbrev yB_u10 := baseRank_108_49
abbrev yT_u10 := tailRank_108_49
theorem hyWU_10 : buildWUTables 108 49 = (yB_u10, yT_u10) := rank_eq_108_49

abbrev yB_u13 := baseRank_93_43
abbrev yT_u13 := tailRank_93_43
theorem hyWU_13 : buildWUTables 93 43 = (yB_u13, yT_u13) := rank_eq_93_43

abbrev yB_u16 := baseRank_108_53
abbrev yT_u16 := tailRank_108_53
theorem hyWU_16 : buildWUTables 108 53 = (yB_u16, yT_u16) := rank_eq_108_53

abbrev yB_u19 := baseRank_208_92
abbrev yT_u19 := tailRank_208_92
theorem hyWU_19 : buildWUTables 208 92 = (yB_u19, yT_u19) := rank_eq_208_92

abbrev yB_u22 := baseRank_338_151
abbrev yT_u22 := tailRank_338_151
theorem hyWU_22 : buildWUTables 338 151 = (yB_u22, yT_u22) := rank_eq_338_151

abbrev yB_u25 := baseRank_120_55
abbrev yT_u25 := tailRank_120_55
theorem hyWU_25 : buildWUTables 120 55 = (yB_u25, yT_u25) := rank_eq_120_55

abbrev yB_u28 := baseRank_160_72
abbrev yT_u28 := tailRank_160_72
theorem hyWU_28 : buildWUTables 160 72 = (yB_u28, yT_u28) := rank_eq_160_72

abbrev yB_u31 := baseRank_124_61
abbrev yT_u31 := tailRank_124_61
theorem hyWU_31 : buildWUTables 124 61 = (yB_u31, yT_u31) := rank_eq_124_61

abbrev yB_u34 := baseRank_186_84
abbrev yT_u34 := tailRank_186_84
theorem hyWU_34 : buildWUTables 186 84 = (yB_u34, yT_u34) := rank_eq_186_84

end Koala7000.Anchor25QCert
