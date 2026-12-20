import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup32
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup41
import ProximityPrize.SubmissionLower.AnchorRankGroup45
import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorRankGroup7
import ProximityPrize.SubmissionLower.Anchor25QCertTypes

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

abbrev yB_u1 := baseRank_71_31
abbrev yT_u1 := tailRank_71_31
theorem hyWU_1 : buildWUTables 71 31 = (yB_u1, yT_u1) := rank_eq_71_31

abbrev yB_u4 := baseRank_55_25
abbrev yT_u4 := tailRank_55_25
theorem hyWU_4 : buildWUTables 55 25 = (yB_u4, yT_u4) := rank_eq_55_25

abbrev yB_u7 := baseRank_83_38
abbrev yT_u7 := tailRank_83_38
theorem hyWU_7 : buildWUTables 83 38 = (yB_u7, yT_u7) := rank_eq_83_38

abbrev yB_u10 := baseRank_58_25
abbrev yT_u10 := tailRank_58_25
theorem hyWU_10 : buildWUTables 58 25 = (yB_u10, yT_u10) := rank_eq_58_25

abbrev yB_u13 := baseRank_63_28
abbrev yT_u13 := tailRank_63_28
theorem hyWU_13 : buildWUTables 63 28 = (yB_u13, yT_u13) := rank_eq_63_28

abbrev yB_u16 := baseRank_84_38
abbrev yT_u16 := tailRank_84_38
theorem hyWU_16 : buildWUTables 84 38 = (yB_u16, yT_u16) := rank_eq_84_38

abbrev yB_u19 := baseRank_69_31
abbrev yT_u19 := tailRank_69_31
theorem hyWU_19 : buildWUTables 69 31 = (yB_u19, yT_u19) := rank_eq_69_31

abbrev yB_u22 := baseRank_74_36
abbrev yT_u22 := tailRank_74_36
theorem hyWU_22 : buildWUTables 74 36 = (yB_u22, yT_u22) := rank_eq_74_36

abbrev yB_u25 := baseRank_84_41
abbrev yT_u25 := tailRank_84_41
theorem hyWU_25 : buildWUTables 84 41 = (yB_u25, yT_u25) := rank_eq_84_41

abbrev yB_u28 := baseRank_128_62
abbrev yT_u28 := tailRank_128_62
theorem hyWU_28 : buildWUTables 128 62 = (yB_u28, yT_u28) := rank_eq_128_62

abbrev yB_u31 := baseRank_123_57
abbrev yT_u31 := tailRank_123_57
theorem hyWU_31 : buildWUTables 123 57 = (yB_u31, yT_u31) := rank_eq_123_57

abbrev yB_u34 := baseRank_89_40
abbrev yT_u34 := tailRank_89_40
theorem hyWU_34 : buildWUTables 89 40 = (yB_u34, yT_u34) := rank_eq_89_40

end Koala7000.Anchor25QCert
