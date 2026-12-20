import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup32
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup38
import ProximityPrize.SubmissionLower.AnchorRankGroup41
import ProximityPrize.SubmissionLower.AnchorRankGroup42
import ProximityPrize.SubmissionLower.AnchorRankGroup43
import ProximityPrize.SubmissionLower.AnchorRankGroup44
import ProximityPrize.SubmissionLower.AnchorRankGroup46
import ProximityPrize.SubmissionLower.AnchorRankGroup48
import ProximityPrize.SubmissionLower.AnchorRankGroup5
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

abbrev yB_u0 := baseRank_71_32
abbrev yT_u0 := tailRank_71_32
theorem hyWU_0 : buildWUTables 71 32 = (yB_u0, yT_u0) := rank_eq_71_32

abbrev yB_u3 := baseRank_55_25
abbrev yT_u3 := tailRank_55_25
theorem hyWU_3 : buildWUTables 55 25 = (yB_u3, yT_u3) := rank_eq_55_25

abbrev yB_u6 := baseRank_77_38
abbrev yT_u6 := tailRank_77_38
theorem hyWU_6 : buildWUTables 77 38 = (yB_u6, yT_u6) := rank_eq_77_38

abbrev yB_u9 := baseRank_85_40
abbrev yT_u9 := tailRank_85_40
theorem hyWU_9 : buildWUTables 85 40 = (yB_u9, yT_u9) := rank_eq_85_40

abbrev yB_u12 := baseRank_80_36
abbrev yT_u12 := tailRank_80_36
theorem hyWU_12 : buildWUTables 80 36 = (yB_u12, yT_u12) := rank_eq_80_36

abbrev yB_u15 := baseRank_60_27
abbrev yT_u15 := tailRank_60_27
theorem hyWU_15 : buildWUTables 60 27 = (yB_u15, yT_u15) := rank_eq_60_27

abbrev yB_u18 := baseRank_84_38
abbrev yT_u18 := tailRank_84_38
theorem hyWU_18 : buildWUTables 84 38 = (yB_u18, yT_u18) := rank_eq_84_38

abbrev yB_u21 := baseRank_112_54
abbrev yT_u21 := tailRank_112_54
theorem hyWU_21 : buildWUTables 112 54 = (yB_u21, yT_u21) := rank_eq_112_54

abbrev yB_u24 := baseRank_96_47
abbrev yT_u24 := tailRank_96_47
theorem hyWU_24 : buildWUTables 96 47 = (yB_u24, yT_u24) := rank_eq_96_47

abbrev yB_u27 := baseRank_100_48
abbrev yT_u27 := tailRank_100_48
theorem hyWU_27 : buildWUTables 100 48 = (yB_u27, yT_u27) := rank_eq_100_48

abbrev yB_u30 := baseRank_122_58
abbrev yT_u30 := tailRank_122_58
theorem hyWU_30 : buildWUTables 122 58 = (yB_u30, yT_u30) := rank_eq_122_58

abbrev yB_u33 := baseRank_63_28
abbrev yT_u33 := tailRank_63_28
theorem hyWU_33 : buildWUTables 63 28 = (yB_u33, yT_u33) := rank_eq_63_28

abbrev yB_u36 := baseRank_103_47
abbrev yT_u36 := tailRank_103_47
theorem hyWU_36 : buildWUTables 103 47 = (yB_u36, yT_u36) := rank_eq_103_47

abbrev yB_u39 := baseRank_122_55
abbrev yT_u39 := tailRank_122_55
theorem hyWU_39 : buildWUTables 122 55 = (yB_u39, yT_u39) := rank_eq_122_55

abbrev yB_u42 := baseRank_91_43
abbrev yT_u42 := tailRank_91_43
theorem hyWU_42 : buildWUTables 91 43 = (yB_u42, yT_u42) := rank_eq_91_43

abbrev yB_u45 := baseRank_90_44
abbrev yT_u45 := tailRank_90_44
theorem hyWU_45 : buildWUTables 90 44 = (yB_u45, yT_u45) := rank_eq_90_44

abbrev yB_u48 := baseRank_135_62
abbrev yT_u48 := tailRank_135_62
theorem hyWU_48 : buildWUTables 135 62 = (yB_u48, yT_u48) := rank_eq_135_62

abbrev yB_u51 := baseRank_148_70
abbrev yT_u51 := tailRank_148_70
theorem hyWU_51 : buildWUTables 148 70 = (yB_u51, yT_u51) := rank_eq_148_70

abbrev yB_u54 := baseRank_142_71
abbrev yT_u54 := tailRank_142_71
theorem hyWU_54 : buildWUTables 142 71 = (yB_u54, yT_u54) := rank_eq_142_71

abbrev yB_u57 := baseRank_101_46
abbrev yT_u57 := tailRank_101_46
theorem hyWU_57 : buildWUTables 101 46 = (yB_u57, yT_u57) := rank_eq_101_46

abbrev yB_u60 := baseRank_82_37
abbrev yT_u60 := tailRank_82_37
theorem hyWU_60 : buildWUTables 82 37 = (yB_u60, yT_u60) := rank_eq_82_37

abbrev yB_u63 := baseRank_87_43
abbrev yT_u63 := tailRank_87_43
theorem hyWU_63 : buildWUTables 87 43 = (yB_u63, yT_u63) := rank_eq_87_43

abbrev yB_u66 := baseRank_148_72
abbrev yT_u66 := tailRank_148_72
theorem hyWU_66 : buildWUTables 148 72 = (yB_u66, yT_u66) := rank_eq_148_72

abbrev yB_u69 := baseRank_166_79
abbrev yT_u69 := tailRank_166_79
theorem hyWU_69 : buildWUTables 166 79 = (yB_u69, yT_u69) := rank_eq_166_79

end Koala7000.Anchor25QCert
