import ProximityPrize.SubmissionBinaryLower.JointCrossLeaf6412_00
import ProximityPrize.SubmissionBinaryLower.JointCrossLeaf6412_08
import ProximityPrize.SubmissionBinaryLower.JointCrossLeaf6412_09
import ProximityPrize.SubmissionBinaryLower.JointCrossLeaf6412_10
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.jointCrossPass6412
set_option autoImplicit false
set_option maxHeartbeats 1100000
theorem close1_3 (x : ℕ→ℚ) (src : B6412DirectRaw.NativeRows x) (p0 : alphaNonzeroCrossJoint6412.PriceFailure x) (p1 : B6412DirectRaw.CompanionUpper x) (p2 : B6412DirectRaw.FourthUpper x) (p3 : B6412DirectRaw.PolarUpper x) (p4 : B6412DirectRaw.SecondPlaneUpper x) (a102 : P102 x) (a107 : P107 x) (a701 : P701 x) (a803 : P803 x) : False := by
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
  · exact leaf98 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a30 a701 a803
  · exact leaf98 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a30 a701 a803
  · exact leaf98 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a30 a701 a803
  · exact leaf98 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a30 a701 a803
  · exact leaf99 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a30 a701 a803
  · exact leaf99 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a30 a701 a803
  · exact leaf99 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a30 a701 a803
  · exact leaf99 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a30 a701 a803
  · exact leaf100 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a30 a701 a803
  · exact leaf100 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a30 a701 a803
  · exact leaf100 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a30 a701 a803
  · exact leaf100 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a30 a701 a803
  · exact leaf101 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a30 a701 a803
  · exact leaf101 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a30 a701 a803
  · exact leaf101 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a30 a701 a803
  · exact leaf101 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a30 a701 a803
  · exact leaf102 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a30 a701 a803
  · exact leaf102 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a30 a701 a803
  · exact leaf103 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a30 a701 a803
  · exact leaf104 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a30 a701 a803
  · exact leaf105 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a30 a701 a803
  · exact leaf105 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a30 a701 a803
  · exact leaf103 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a30 a701 a803
  · exact leaf104 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a30 a701 a803
  · exact leaf106 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a31 a701 a803
  · exact leaf106 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a31 a701 a803
  · exact leaf106 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a31 a701 a803
  · exact leaf106 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a31 a701 a803
  · exact leaf107 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a31 a701 a803
  · exact leaf107 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a31 a701 a803
  · exact leaf107 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a31 a701 a803
  · exact leaf107 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a31 a701 a803
  · exact leaf108 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a31 a701 a803
  · exact leaf108 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a31 a701 a803
  · exact leaf108 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a31 a701 a803
  · exact leaf108 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a31 a701 a803
  · exact leaf109 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a31 a701 a803
  · exact leaf109 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a31 a701 a803
  · exact leaf109 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a31 a701 a803
  · exact leaf109 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a31 a701 a803
  · exact leaf110 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a31 a701 a803
  · exact leaf110 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a31 a701 a803
  · exact leaf111 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a31 a701 a803
  · exact leaf112 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a31 a701 a803
  · exact leaf113 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a31 a701 a803
  · exact leaf113 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a31 a701 a803
  · exact leaf111 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a31 a701 a803
  · exact leaf112 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a31 a701 a803
  · exact leaf114 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a32 a701 a803
  · exact leaf114 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a32 a701 a803
  · exact leaf114 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a32 a701 a803
  · exact leaf114 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a32 a701 a803
  · exact leaf115 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a32 a701 a803
  · exact leaf115 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a32 a701 a803
  · exact leaf115 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a32 a701 a803
  · exact leaf115 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a32 a701 a803
  · exact leaf116 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a32 a701 a803
  · exact leaf116 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a32 a701 a803
  · exact leaf116 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a32 a701 a803
  · exact leaf116 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a32 a701 a803
  · exact leaf117 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a32 a701 a803
  · exact leaf117 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a32 a701 a803
  · exact leaf117 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a32 a701 a803
  · exact leaf117 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a32 a701 a803
  · exact leaf118 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a32 a701 a803
  · exact leaf118 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a32 a701 a803
  · exact leaf119 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a32 a701 a803
  · exact leaf120 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a32 a701 a803
  · exact leaf121 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a32 a701 a803
  · exact leaf121 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a32 a701 a803
  · exact leaf119 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a32 a701 a803
  · exact leaf120 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a32 a701 a803
  · exact leaf122 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a33 a701 a803
  · exact leaf122 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a33 a701 a803
  · exact leaf122 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a33 a701 a803
  · exact leaf122 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a33 a701 a803
  · exact leaf123 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a33 a701 a803
  · exact leaf123 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a33 a701 a803
  · exact leaf123 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a33 a701 a803
  · exact leaf123 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a33 a701 a803
  · exact leaf124 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a33 a701 a803
  · exact leaf124 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a33 a701 a803
  · exact leaf124 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a33 a701 a803
  · exact leaf124 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a33 a701 a803
  · exact leaf125 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a33 a701 a803
  · exact leaf125 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a33 a701 a803
  · exact leaf125 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a33 a701 a803
  · exact leaf125 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a33 a701 a803
  · exact leaf126 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a33 a701 a803
  · exact leaf126 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a33 a701 a803
  · exact leaf127 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a33 a701 a803
  · exact leaf128 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a33 a701 a803
  · exact leaf129 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a33 a701 a803
  · exact leaf129 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a33 a701 a803
  · exact leaf127 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a33 a701 a803
  · exact leaf128 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a33 a701 a803
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.jointCrossPass6412
