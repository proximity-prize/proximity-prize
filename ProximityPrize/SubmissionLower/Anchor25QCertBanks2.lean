import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup32
import ProximityPrize.SubmissionLower.AnchorRankGroup34
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup41
import ProximityPrize.SubmissionLower.AnchorRankGroup42
import ProximityPrize.SubmissionLower.AnchorRankGroup47
import ProximityPrize.SubmissionLower.Anchor25QCertTypes

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

abbrev yB_u2 := baseRank_70_34
abbrev yT_u2 := tailRank_70_34
theorem hyWU_2 : buildWUTables 70 34 = (yB_u2, yT_u2) := rank_eq_70_34

abbrev yB_u5 := baseRank_88_43
abbrev yT_u5 := tailRank_88_43
theorem hyWU_5 : buildWUTables 88 43 = (yB_u5, yT_u5) := rank_eq_88_43

abbrev yB_u8 := baseRank_99_47
abbrev yT_u8 := tailRank_99_47
theorem hyWU_8 : buildWUTables 99 47 = (yB_u8, yT_u8) := rank_eq_99_47

abbrev yB_u11 := baseRank_118_57
abbrev yT_u11 := tailRank_118_57
theorem hyWU_11 : buildWUTables 118 57 = (yB_u11, yT_u11) := rank_eq_118_57

abbrev yB_u14 := baseRank_65_29
abbrev yT_u14 := tailRank_65_29
theorem hyWU_14 : buildWUTables 65 29 = (yB_u14, yT_u14) := rank_eq_65_29

abbrev yB_u17 := baseRank_66_30
abbrev yT_u17 := tailRank_66_30
theorem hyWU_17 : buildWUTables 66 30 = (yB_u17, yT_u17) := rank_eq_66_30

abbrev yB_u20 := baseRank_116_54
abbrev yT_u20 := tailRank_116_54
theorem hyWU_20 : buildWUTables 116 54 = (yB_u20, yT_u20) := rank_eq_116_54

abbrev yB_u23 := baseRank_88_40
abbrev yT_u23 := tailRank_88_40
theorem hyWU_23 : buildWUTables 88 40 = (yB_u23, yT_u23) := rank_eq_88_40

abbrev yB_u26 := baseRank_120_56
abbrev yT_u26 := tailRank_120_56
theorem hyWU_26 : buildWUTables 120 56 = (yB_u26, yT_u26) := rank_eq_120_56

abbrev yB_u29 := baseRank_120_58
abbrev yT_u29 := tailRank_120_58
theorem hyWU_29 : buildWUTables 120 58 = (yB_u29, yT_u29) := rank_eq_120_58

abbrev yB_u32 := baseRank_100_47
abbrev yT_u32 := tailRank_100_47
theorem hyWU_32 : buildWUTables 100 47 = (yB_u32, yT_u32) := rank_eq_100_47

abbrev yB_u35 := baseRank_97_44
abbrev yT_u35 := tailRank_97_44
theorem hyWU_35 : buildWUTables 97 44 = (yB_u35, yT_u35) := rank_eq_97_44

abbrev yB_u38 := baseRank_112_51
abbrev yT_u38 := tailRank_112_51
theorem hyWU_38 : buildWUTables 112 51 = (yB_u38, yT_u38) := rank_eq_112_51

abbrev yB_u41 := baseRank_93_43
abbrev yT_u41 := tailRank_93_43
theorem hyWU_41 : buildWUTables 93 43 = (yB_u41, yT_u41) := rank_eq_93_43

abbrev yB_u44 := baseRank_58_25
abbrev yT_u44 := tailRank_58_25
theorem hyWU_44 : buildWUTables 58 25 = (yB_u44, yT_u44) := rank_eq_58_25

abbrev yB_u47 := baseRank_92_44
abbrev yT_u47 := tailRank_92_44
theorem hyWU_47 : buildWUTables 92 44 = (yB_u47, yT_u47) := rank_eq_92_44

abbrev yB_u50 := baseRank_142_69
abbrev yT_u50 := tailRank_142_69
theorem hyWU_50 : buildWUTables 142 69 = (yB_u50, yT_u50) := rank_eq_142_69

abbrev yB_u53 := baseRank_128_62
abbrev yT_u53 := tailRank_128_62
theorem hyWU_53 : buildWUTables 128 62 = (yB_u53, yT_u53) := rank_eq_128_62

abbrev yB_u56 := baseRank_144_70
abbrev yT_u56 := tailRank_144_70
theorem hyWU_56 : buildWUTables 144 70 = (yB_u56, yT_u56) := rank_eq_144_70

abbrev yB_u59 := baseRank_89_40
abbrev yT_u59 := tailRank_89_40
theorem hyWU_59 : buildWUTables 89 40 = (yB_u59, yT_u59) := rank_eq_89_40

abbrev yB_u62 := baseRank_81_40
abbrev yT_u62 := tailRank_81_40
theorem hyWU_62 : buildWUTables 81 40 = (yB_u62, yT_u62) := rank_eq_81_40

abbrev yB_u65 := baseRank_75_34
abbrev yT_u65 := tailRank_75_34
theorem hyWU_65 : buildWUTables 75 34 = (yB_u65, yT_u65) := rank_eq_75_34

abbrev yB_u68 := baseRank_166_83
abbrev yT_u68 := tailRank_166_83
theorem hyWU_68 : buildWUTables 166 83 = (yB_u68, yT_u68) := rank_eq_166_83

end Koala7000.Anchor25QCert
