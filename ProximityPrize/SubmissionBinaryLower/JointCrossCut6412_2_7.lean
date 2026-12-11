import ProximityPrize.SubmissionBinaryLower.JointCrossLeaf6412_00
import ProximityPrize.SubmissionBinaryLower.JointCrossLeaf6412_18
import ProximityPrize.SubmissionBinaryLower.JointCrossLeaf6412_19
import ProximityPrize.SubmissionBinaryLower.JointCrossLeaf6412_20
import ProximityPrize.SubmissionBinaryLower.JointCrossLeaf6412_21
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.jointCrossPass6412
set_option autoImplicit false
set_option maxHeartbeats 1100000
theorem close2_7 (x : ℕ→ℚ) (src : B6412DirectRaw.NativeRows x) (p0 : alphaNonzeroCrossJoint6412.PriceFailure x) (p1 : B6412DirectRaw.CompanionUpper x) (p2 : B6412DirectRaw.FourthUpper x) (p3 : B6412DirectRaw.PolarUpper x) (p4 : B6412DirectRaw.SecondPlaneUpper x) (a102 : P102 x) (a107 : P107 x) (a701 : P701 x) (a807 : P807 x) : False := by
  rcases p0 with a19|a29|a30|a31|a32|a33 <;> rcases p1 with a20|a28 <;> rcases p2 with a21|a26|a27 <;> rcases p3 with a22|a25 <;> rcases p4 with a23|a24
  · exact leaf0 x src.row2 src.row4 src.row5 src.row6 a19 a102 a107
  · exact leaf0 x src.row2 src.row4 src.row5 src.row6 a19 a102 a107
  · exact leaf0 x src.row2 src.row4 src.row5 src.row6 a19 a102 a107
  · exact leaf0 x src.row2 src.row4 src.row5 src.row6 a19 a102 a107
  · exact leaf0 x src.row2 src.row4 src.row5 src.row6 a19 a102 a107
  · exact leaf0 x src.row2 src.row4 src.row5 src.row6 a19 a102 a107
  · exact leaf0 x src.row2 src.row4 src.row5 src.row6 a19 a102 a107
  · exact leaf0 x src.row2 src.row4 src.row5 src.row6 a19 a102 a107
  · exact leaf0 x src.row2 src.row4 src.row5 src.row6 a19 a102 a107
  · exact leaf0 x src.row2 src.row4 src.row5 src.row6 a19 a102 a107
  · exact leaf0 x src.row2 src.row4 src.row5 src.row6 a19 a102 a107
  · exact leaf0 x src.row2 src.row4 src.row5 src.row6 a19 a102 a107
  · exact leaf0 x src.row2 src.row4 src.row5 src.row6 a19 a102 a107
  · exact leaf0 x src.row2 src.row4 src.row5 src.row6 a19 a102 a107
  · exact leaf0 x src.row2 src.row4 src.row5 src.row6 a19 a102 a107
  · exact leaf0 x src.row2 src.row4 src.row5 src.row6 a19 a102 a107
  · exact leaf0 x src.row2 src.row4 src.row5 src.row6 a19 a102 a107
  · exact leaf0 x src.row2 src.row4 src.row5 src.row6 a19 a102 a107
  · exact leaf0 x src.row2 src.row4 src.row5 src.row6 a19 a102 a107
  · exact leaf0 x src.row2 src.row4 src.row5 src.row6 a19 a102 a107
  · exact leaf0 x src.row2 src.row4 src.row5 src.row6 a19 a102 a107
  · exact leaf0 x src.row2 src.row4 src.row5 src.row6 a19 a102 a107
  · exact leaf0 x src.row2 src.row4 src.row5 src.row6 a19 a102 a107
  · exact leaf0 x src.row2 src.row4 src.row5 src.row6 a19 a102 a107
  · exact leaf1 x src.row2 src.row4 src.row5 src.row6 a29 a102 a107
  · exact leaf1 x src.row2 src.row4 src.row5 src.row6 a29 a102 a107
  · exact leaf1 x src.row2 src.row4 src.row5 src.row6 a29 a102 a107
  · exact leaf1 x src.row2 src.row4 src.row5 src.row6 a29 a102 a107
  · exact leaf1 x src.row2 src.row4 src.row5 src.row6 a29 a102 a107
  · exact leaf1 x src.row2 src.row4 src.row5 src.row6 a29 a102 a107
  · exact leaf1 x src.row2 src.row4 src.row5 src.row6 a29 a102 a107
  · exact leaf1 x src.row2 src.row4 src.row5 src.row6 a29 a102 a107
  · exact leaf1 x src.row2 src.row4 src.row5 src.row6 a29 a102 a107
  · exact leaf1 x src.row2 src.row4 src.row5 src.row6 a29 a102 a107
  · exact leaf1 x src.row2 src.row4 src.row5 src.row6 a29 a102 a107
  · exact leaf1 x src.row2 src.row4 src.row5 src.row6 a29 a102 a107
  · exact leaf1 x src.row2 src.row4 src.row5 src.row6 a29 a102 a107
  · exact leaf1 x src.row2 src.row4 src.row5 src.row6 a29 a102 a107
  · exact leaf1 x src.row2 src.row4 src.row5 src.row6 a29 a102 a107
  · exact leaf1 x src.row2 src.row4 src.row5 src.row6 a29 a102 a107
  · exact leaf1 x src.row2 src.row4 src.row5 src.row6 a29 a102 a107
  · exact leaf1 x src.row2 src.row4 src.row5 src.row6 a29 a102 a107
  · exact leaf1 x src.row2 src.row4 src.row5 src.row6 a29 a102 a107
  · exact leaf1 x src.row2 src.row4 src.row5 src.row6 a29 a102 a107
  · exact leaf1 x src.row2 src.row4 src.row5 src.row6 a29 a102 a107
  · exact leaf1 x src.row2 src.row4 src.row5 src.row6 a29 a102 a107
  · exact leaf1 x src.row2 src.row4 src.row5 src.row6 a29 a102 a107
  · exact leaf1 x src.row2 src.row4 src.row5 src.row6 a29 a102 a107
  · exact leaf226 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a30 a701 a807
  · exact leaf226 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a30 a701 a807
  · exact leaf226 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a30 a701 a807
  · exact leaf226 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a30 a701 a807
  · exact leaf227 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a30 a701 a807
  · exact leaf227 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a30 a701 a807
  · exact leaf227 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a30 a701 a807
  · exact leaf227 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a30 a701 a807
  · exact leaf228 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a30 a701 a807
  · exact leaf228 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a30 a701 a807
  · exact leaf228 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a30 a701 a807
  · exact leaf228 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a30 a701 a807
  · exact leaf229 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a30 a701 a807
  · exact leaf229 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a30 a701 a807
  · exact leaf229 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a30 a701 a807
  · exact leaf229 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a30 a701 a807
  · exact leaf230 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a30 a701 a807
  · exact leaf230 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a30 a701 a807
  · exact leaf231 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a30 a701 a807
  · exact leaf232 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a30 a701 a807
  · exact leaf233 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a30 a701 a807
  · exact leaf233 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a30 a701 a807
  · exact leaf231 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a30 a701 a807
  · exact leaf232 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a30 a701 a807
  · exact leaf234 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a31 a701 a807
  · exact leaf234 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a31 a701 a807
  · exact leaf234 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a31 a701 a807
  · exact leaf234 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a31 a701 a807
  · exact leaf235 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a31 a701 a807
  · exact leaf235 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a31 a701 a807
  · exact leaf235 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a31 a701 a807
  · exact leaf235 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a31 a701 a807
  · exact leaf236 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a31 a701 a807
  · exact leaf236 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a31 a701 a807
  · exact leaf236 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a31 a701 a807
  · exact leaf236 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a31 a701 a807
  · exact leaf237 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a31 a701 a807
  · exact leaf237 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a31 a701 a807
  · exact leaf237 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a31 a701 a807
  · exact leaf237 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a31 a701 a807
  · exact leaf238 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a31 a701 a807
  · exact leaf238 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a31 a701 a807
  · exact leaf239 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a31 a701 a807
  · exact leaf240 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a31 a701 a807
  · exact leaf241 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a31 a701 a807
  · exact leaf241 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a31 a701 a807
  · exact leaf239 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a31 a701 a807
  · exact leaf240 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a31 a701 a807
  · exact leaf242 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a32 a701 a807
  · exact leaf242 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a32 a701 a807
  · exact leaf242 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a32 a701 a807
  · exact leaf242 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a32 a701 a807
  · exact leaf243 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a32 a701 a807
  · exact leaf243 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a32 a701 a807
  · exact leaf243 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a32 a701 a807
  · exact leaf243 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a32 a701 a807
  · exact leaf244 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a32 a701 a807
  · exact leaf244 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a32 a701 a807
  · exact leaf244 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a32 a701 a807
  · exact leaf244 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a32 a701 a807
  · exact leaf245 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a32 a701 a807
  · exact leaf245 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a32 a701 a807
  · exact leaf245 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a32 a701 a807
  · exact leaf245 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a32 a701 a807
  · exact leaf246 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a32 a701 a807
  · exact leaf246 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a32 a701 a807
  · exact leaf247 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a32 a701 a807
  · exact leaf248 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a32 a701 a807
  · exact leaf249 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a32 a701 a807
  · exact leaf249 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a32 a701 a807
  · exact leaf247 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a32 a701 a807
  · exact leaf248 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a32 a701 a807
  · exact leaf250 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a33 a701 a807
  · exact leaf250 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a33 a701 a807
  · exact leaf250 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a33 a701 a807
  · exact leaf250 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a33 a701 a807
  · exact leaf251 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a33 a701 a807
  · exact leaf251 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a33 a701 a807
  · exact leaf251 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a33 a701 a807
  · exact leaf251 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a33 a701 a807
  · exact leaf252 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a33 a701 a807
  · exact leaf252 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a33 a701 a807
  · exact leaf252 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a33 a701 a807
  · exact leaf252 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a33 a701 a807
  · exact leaf253 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a33 a701 a807
  · exact leaf253 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a33 a701 a807
  · exact leaf253 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a33 a701 a807
  · exact leaf253 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a33 a701 a807
  · exact leaf254 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a33 a701 a807
  · exact leaf254 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a33 a701 a807
  · exact leaf255 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a33 a701 a807
  · exact leaf256 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a33 a701 a807
  · exact leaf257 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a33 a701 a807
  · exact leaf257 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a33 a701 a807
  · exact leaf255 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a33 a701 a807
  · exact leaf256 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a33 a701 a807
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.jointCrossPass6412
