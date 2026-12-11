import ProximityPrize.SubmissionBinaryLower.JointCrossLeaf6412_00
import ProximityPrize.SubmissionBinaryLower.JointCrossLeaf6412_01
import ProximityPrize.SubmissionBinaryLower.JointCrossLeaf6412_02
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.jointCrossPass6412
set_option autoImplicit false
set_option maxHeartbeats 1100000
theorem close1_0 (x : ℕ→ℚ) (src : B6412DirectRaw.NativeRows x) (p0 : alphaNonzeroCrossJoint6412.PriceFailure x) (p1 : B6412DirectRaw.CompanionUpper x) (p2 : B6412DirectRaw.FourthUpper x) (p3 : B6412DirectRaw.PolarUpper x) (p4 : B6412DirectRaw.SecondPlaneUpper x) (a102 : P102 x) (a107 : P107 x) (a701 : P701 x) (a800 : P800 x) : False := by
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
  · exact leaf2 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a30 a701 a800
  · exact leaf2 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a30 a701 a800
  · exact leaf2 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a30 a701 a800
  · exact leaf2 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a30 a701 a800
  · exact leaf3 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a30 a701 a800
  · exact leaf3 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a30 a701 a800
  · exact leaf3 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a30 a701 a800
  · exact leaf3 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a30 a701 a800
  · exact leaf4 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a30 a701 a800
  · exact leaf4 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a30 a701 a800
  · exact leaf4 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a30 a701 a800
  · exact leaf4 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a30 a701 a800
  · exact leaf5 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a30 a701 a800
  · exact leaf5 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a30 a701 a800
  · exact leaf5 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a30 a701 a800
  · exact leaf5 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a30 a701 a800
  · exact leaf6 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a30 a701 a800
  · exact leaf6 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a30 a701 a800
  · exact leaf7 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a30 a701 a800
  · exact leaf8 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a30 a701 a800
  · exact leaf9 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a30 a701 a800
  · exact leaf9 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a30 a701 a800
  · exact leaf7 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a30 a701 a800
  · exact leaf8 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a30 a701 a800
  · exact leaf10 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a31 a701 a800
  · exact leaf10 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a31 a701 a800
  · exact leaf10 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a31 a701 a800
  · exact leaf10 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a31 a701 a800
  · exact leaf11 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a31 a701 a800
  · exact leaf11 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a31 a701 a800
  · exact leaf11 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a31 a701 a800
  · exact leaf11 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a31 a701 a800
  · exact leaf12 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a31 a701 a800
  · exact leaf12 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a31 a701 a800
  · exact leaf12 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a31 a701 a800
  · exact leaf12 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a31 a701 a800
  · exact leaf13 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a31 a701 a800
  · exact leaf13 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a31 a701 a800
  · exact leaf13 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a31 a701 a800
  · exact leaf13 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a31 a701 a800
  · exact leaf14 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a31 a701 a800
  · exact leaf14 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a31 a701 a800
  · exact leaf15 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a31 a701 a800
  · exact leaf16 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a31 a701 a800
  · exact leaf17 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a31 a701 a800
  · exact leaf17 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a31 a701 a800
  · exact leaf15 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a31 a701 a800
  · exact leaf16 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a31 a701 a800
  · exact leaf18 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a32 a701 a800
  · exact leaf18 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a32 a701 a800
  · exact leaf18 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a32 a701 a800
  · exact leaf18 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a32 a701 a800
  · exact leaf19 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a32 a701 a800
  · exact leaf19 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a32 a701 a800
  · exact leaf19 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a32 a701 a800
  · exact leaf19 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a32 a701 a800
  · exact leaf20 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a32 a701 a800
  · exact leaf20 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a32 a701 a800
  · exact leaf20 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a32 a701 a800
  · exact leaf20 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a32 a701 a800
  · exact leaf21 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a32 a701 a800
  · exact leaf21 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a32 a701 a800
  · exact leaf21 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a32 a701 a800
  · exact leaf21 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a32 a701 a800
  · exact leaf22 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a32 a701 a800
  · exact leaf22 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a32 a701 a800
  · exact leaf23 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a32 a701 a800
  · exact leaf24 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a32 a701 a800
  · exact leaf25 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a32 a701 a800
  · exact leaf25 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a32 a701 a800
  · exact leaf23 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a32 a701 a800
  · exact leaf24 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a32 a701 a800
  · exact leaf26 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a33 a701 a800
  · exact leaf26 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a33 a701 a800
  · exact leaf26 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a33 a701 a800
  · exact leaf26 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a33 a701 a800
  · exact leaf27 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a33 a701 a800
  · exact leaf27 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a33 a701 a800
  · exact leaf27 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a33 a701 a800
  · exact leaf27 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a33 a701 a800
  · exact leaf28 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a33 a701 a800
  · exact leaf28 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a33 a701 a800
  · exact leaf28 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a33 a701 a800
  · exact leaf28 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a33 a701 a800
  · exact leaf29 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a33 a701 a800
  · exact leaf29 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a33 a701 a800
  · exact leaf29 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a33 a701 a800
  · exact leaf29 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a33 a701 a800
  · exact leaf30 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a33 a701 a800
  · exact leaf30 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a33 a701 a800
  · exact leaf31 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a33 a701 a800
  · exact leaf32 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a33 a701 a800
  · exact leaf33 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a33 a701 a800
  · exact leaf33 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a33 a701 a800
  · exact leaf31 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a33 a701 a800
  · exact leaf32 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a33 a701 a800
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.jointCrossPass6412
