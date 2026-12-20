import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup33
import ProximityPrize.SubmissionLower.AnchorRankGroup34
import ProximityPrize.SubmissionLower.AnchorRankGroup36
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup41
import ProximityPrize.SubmissionLower.AnchorRankGroup45
import ProximityPrize.SubmissionLower.AnchorRankGroup46
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorRankGroup9
import ProximityPrize.SubmissionLower.Anchor25QCertTypes

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

abbrev yB_u1 := baseRank_73_36
abbrev yT_u1 := tailRank_73_36
theorem hyWU_1 : buildWUTables 73 36 = (yB_u1, yT_u1) := rank_eq_73_36

abbrev yB_u4 := baseRank_74_36
abbrev yT_u4 := tailRank_74_36
theorem hyWU_4 : buildWUTables 74 36 = (yB_u4, yT_u4) := rank_eq_74_36

abbrev yB_u7 := baseRank_68_31
abbrev yT_u7 := tailRank_68_31
theorem hyWU_7 : buildWUTables 68 31 = (yB_u7, yT_u7) := rank_eq_68_31

abbrev yB_u10 := baseRank_92_43
abbrev yT_u10 := tailRank_92_43
theorem hyWU_10 : buildWUTables 92 43 = (yB_u10, yT_u10) := rank_eq_92_43

abbrev yB_u13 := baseRank_79_36
abbrev yT_u13 := tailRank_79_36
theorem hyWU_13 : buildWUTables 79 36 = (yB_u13, yT_u13) := rank_eq_79_36

abbrev yB_u16 := baseRank_69_31
abbrev yT_u16 := tailRank_69_31
theorem hyWU_16 : buildWUTables 69 31 = (yB_u16, yT_u16) := rank_eq_69_31

abbrev yB_u19 := baseRank_83_38
abbrev yT_u19 := tailRank_83_38
theorem hyWU_19 : buildWUTables 83 38 = (yB_u19, yT_u19) := rank_eq_83_38

abbrev yB_u22 := baseRank_101_48
abbrev yT_u22 := tailRank_101_48
theorem hyWU_22 : buildWUTables 101 48 = (yB_u22, yT_u22) := rank_eq_101_48

abbrev yB_u25 := baseRank_116_58
abbrev yT_u25 := tailRank_116_58
theorem hyWU_25 : buildWUTables 116 58 = (yB_u25, yT_u25) := rank_eq_116_58

abbrev yB_u28 := baseRank_116_56
abbrev yT_u28 := tailRank_116_56
theorem hyWU_28 : buildWUTables 116 56 = (yB_u28, yT_u28) := rank_eq_116_56

abbrev yB_u31 := baseRank_122_56
abbrev yT_u31 := tailRank_122_56
theorem hyWU_31 : buildWUTables 122 56 = (yB_u31, yT_u31) := rank_eq_122_56

abbrev yB_u34 := baseRank_74_34
abbrev yT_u34 := tailRank_74_34
theorem hyWU_34 : buildWUTables 74 34 = (yB_u34, yT_u34) := rank_eq_74_34

abbrev yB_u37 := baseRank_104_50
abbrev yT_u37 := tailRank_104_50
theorem hyWU_37 : buildWUTables 104 50 = (yB_u37, yT_u37) := rank_eq_104_50

abbrev yB_u40 := baseRank_118_54
abbrev yT_u40 := tailRank_118_54
theorem hyWU_40 : buildWUTables 118 54 = (yB_u40, yT_u40) := rank_eq_118_54

abbrev yB_u43 := baseRank_71_31
abbrev yT_u43 := tailRank_71_31
theorem hyWU_43 : buildWUTables 71 31 = (yB_u43, yT_u43) := rank_eq_71_31

abbrev yB_u46 := baseRank_91_42
abbrev yT_u46 := tailRank_91_42
theorem hyWU_46 : buildWUTables 91 42 = (yB_u46, yT_u46) := rank_eq_91_42

abbrev yB_u49 := baseRank_123_60
abbrev yT_u49 := tailRank_123_60
theorem hyWU_49 : buildWUTables 123 60 = (yB_u49, yT_u49) := rank_eq_123_60

abbrev yB_u52 := baseRank_143_70
abbrev yT_u52 := tailRank_143_70
theorem hyWU_52 : buildWUTables 143 70 = (yB_u52, yT_u52) := rank_eq_143_70

abbrev yB_u55 := baseRank_81_38
abbrev yT_u55 := tailRank_81_38
theorem hyWU_55 : buildWUTables 81 38 = (yB_u55, yT_u55) := rank_eq_81_38

abbrev yB_u58 := baseRank_122_59
abbrev yT_u58 := tailRank_122_59
theorem hyWU_58 : buildWUTables 122 59 = (yB_u58, yT_u58) := rank_eq_122_59

abbrev yB_u61 := baseRank_91_41
abbrev yT_u61 := tailRank_91_41
theorem hyWU_61 : buildWUTables 91 41 = (yB_u61, yT_u61) := rank_eq_91_41

abbrev yB_u64 := baseRank_84_41
abbrev yT_u64 := tailRank_84_41
theorem hyWU_64 : buildWUTables 84 41 = (yB_u64, yT_u64) := rank_eq_84_41

abbrev yB_u67 := baseRank_166_81
abbrev yT_u67 := tailRank_166_81
theorem hyWU_67 : buildWUTables 166 81 = (yB_u67, yT_u67) := rank_eq_166_81

end Koala7000.Anchor25QCert
