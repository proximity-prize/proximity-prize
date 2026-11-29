import ProximityPrize.SubmissionBinaryLower.DensityCover6407
import ProximityPrize.SubmissionBinaryLower.Binary6407LargeGapCover
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BinaryLargeGap

/-- For a degree-bounded slope-linear factor, one slot allowance bounds the
family of bad labels with gap at least 20,972. -/
theorem large_gap_6407 : Claim := labels_of_large_gap_cover cover1 cover2

end ProximityPrize.SubmissionBinaryLower.BinaryLargeGap
