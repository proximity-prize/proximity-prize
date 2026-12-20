import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup34
import ProximityPrize.SubmissionLower.AnchorRankGroup38
import ProximityPrize.SubmissionLower.AnchorRankGroup43
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.Anchor25QCertTypes

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

abbrev yB_u0 := baseRank_100_47
abbrev yT_u0 := tailRank_100_47
theorem hyWU_0 : buildWUTables 100 47 = (yB_u0, yT_u0) := rank_eq_100_47

abbrev yB_u3 := baseRank_73_36
abbrev yT_u3 := tailRank_73_36
theorem hyWU_3 : buildWUTables 73 36 = (yB_u3, yT_u3) := rank_eq_73_36

abbrev yB_u6 := baseRank_60_27
abbrev yT_u6 := tailRank_60_27
theorem hyWU_6 : buildWUTables 60 27 = (yB_u6, yT_u6) := rank_eq_60_27

abbrev yB_u9 := baseRank_71_32
abbrev yT_u9 := tailRank_71_32
theorem hyWU_9 : buildWUTables 71 32 = (yB_u9, yT_u9) := rank_eq_71_32

abbrev yB_u12 := baseRank_77_38
abbrev yT_u12 := tailRank_77_38
theorem hyWU_12 : buildWUTables 77 38 = (yB_u12, yT_u12) := rank_eq_77_38

abbrev yB_u15 := baseRank_66_30
abbrev yT_u15 := tailRank_66_30
theorem hyWU_15 : buildWUTables 66 30 = (yB_u15, yT_u15) := rank_eq_66_30

abbrev yB_u18 := baseRank_91_43
abbrev yT_u18 := tailRank_91_43
theorem hyWU_18 : buildWUTables 91 43 = (yB_u18, yT_u18) := rank_eq_91_43

abbrev yB_u21 := baseRank_91_42
abbrev yT_u21 := tailRank_91_42
theorem hyWU_21 : buildWUTables 91 42 = (yB_u21, yT_u21) := rank_eq_91_42

abbrev yB_u24 := baseRank_112_54
abbrev yT_u24 := tailRank_112_54
theorem hyWU_24 : buildWUTables 112 54 = (yB_u24, yT_u24) := rank_eq_112_54

abbrev yB_u27 := baseRank_122_59
abbrev yT_u27 := tailRank_122_59
theorem hyWU_27 : buildWUTables 122 59 = (yB_u27, yT_u27) := rank_eq_122_59

abbrev yB_u30 := baseRank_99_47
abbrev yT_u30 := tailRank_99_47
theorem hyWU_30 : buildWUTables 99 47 = (yB_u30, yT_u30) := rank_eq_99_47

abbrev yB_u33 := baseRank_92_44
abbrev yT_u33 := tailRank_92_44
theorem hyWU_33 : buildWUTables 92 44 = (yB_u33, yT_u33) := rank_eq_92_44

end Koala7000.Anchor25QCert
