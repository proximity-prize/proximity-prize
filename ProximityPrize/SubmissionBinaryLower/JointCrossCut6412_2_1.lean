import ProximityPrize.SubmissionBinaryLower.JointCrossLeaf6412_00
import ProximityPrize.SubmissionBinaryLower.JointCrossLeaf6412_02
import ProximityPrize.SubmissionBinaryLower.JointCrossLeaf6412_03
import ProximityPrize.SubmissionBinaryLower.JointCrossLeaf6412_04
import ProximityPrize.SubmissionBinaryLower.JointCrossLeaf6412_05
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.jointCrossPass6412
set_option autoImplicit false
set_option maxHeartbeats 1100000
theorem close2_1 (x : ℕ→ℚ) (src : B6412DirectRaw.NativeRows x) (p0 : alphaNonzeroCrossJoint6412.PriceFailure x) (p1 : B6412DirectRaw.CompanionUpper x) (p2 : B6412DirectRaw.FourthUpper x) (p3 : B6412DirectRaw.PolarUpper x) (p4 : B6412DirectRaw.SecondPlaneUpper x) (a102 : P102 x) (a107 : P107 x) (a701 : P701 x) (a801 : P801 x) : False := by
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
  · exact leaf34 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a30 a701 a801
  · exact leaf34 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a30 a701 a801
  · exact leaf34 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a30 a701 a801
  · exact leaf34 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a30 a701 a801
  · exact leaf35 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a30 a701 a801
  · exact leaf35 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a30 a701 a801
  · exact leaf35 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a30 a701 a801
  · exact leaf35 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a30 a701 a801
  · exact leaf36 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a30 a701 a801
  · exact leaf36 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a30 a701 a801
  · exact leaf36 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a30 a701 a801
  · exact leaf36 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a30 a701 a801
  · exact leaf37 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a30 a701 a801
  · exact leaf37 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a30 a701 a801
  · exact leaf37 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a30 a701 a801
  · exact leaf37 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a30 a701 a801
  · exact leaf38 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a30 a701 a801
  · exact leaf38 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a30 a701 a801
  · exact leaf39 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a30 a701 a801
  · exact leaf40 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a30 a701 a801
  · exact leaf41 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a30 a701 a801
  · exact leaf41 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a30 a701 a801
  · exact leaf39 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a30 a701 a801
  · exact leaf40 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a30 a701 a801
  · exact leaf42 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a31 a701 a801
  · exact leaf42 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a31 a701 a801
  · exact leaf42 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a31 a701 a801
  · exact leaf42 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a31 a701 a801
  · exact leaf43 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a31 a701 a801
  · exact leaf43 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a31 a701 a801
  · exact leaf43 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a31 a701 a801
  · exact leaf43 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a31 a701 a801
  · exact leaf44 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a31 a701 a801
  · exact leaf44 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a31 a701 a801
  · exact leaf44 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a31 a701 a801
  · exact leaf44 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a31 a701 a801
  · exact leaf45 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a31 a701 a801
  · exact leaf45 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a31 a701 a801
  · exact leaf45 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a31 a701 a801
  · exact leaf45 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a31 a701 a801
  · exact leaf46 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a31 a701 a801
  · exact leaf46 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a31 a701 a801
  · exact leaf47 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a31 a701 a801
  · exact leaf48 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a31 a701 a801
  · exact leaf49 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a31 a701 a801
  · exact leaf49 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a31 a701 a801
  · exact leaf47 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a31 a701 a801
  · exact leaf48 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a31 a701 a801
  · exact leaf50 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a32 a701 a801
  · exact leaf50 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a32 a701 a801
  · exact leaf50 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a32 a701 a801
  · exact leaf50 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a32 a701 a801
  · exact leaf51 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a32 a701 a801
  · exact leaf51 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a32 a701 a801
  · exact leaf51 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a32 a701 a801
  · exact leaf51 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a32 a701 a801
  · exact leaf52 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a32 a701 a801
  · exact leaf52 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a32 a701 a801
  · exact leaf52 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a32 a701 a801
  · exact leaf52 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a32 a701 a801
  · exact leaf53 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a32 a701 a801
  · exact leaf53 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a32 a701 a801
  · exact leaf53 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a32 a701 a801
  · exact leaf53 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a32 a701 a801
  · exact leaf54 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a32 a701 a801
  · exact leaf54 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a32 a701 a801
  · exact leaf55 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a32 a701 a801
  · exact leaf56 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a32 a701 a801
  · exact leaf57 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a32 a701 a801
  · exact leaf57 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a32 a701 a801
  · exact leaf55 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a32 a701 a801
  · exact leaf56 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a32 a701 a801
  · exact leaf58 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a33 a701 a801
  · exact leaf58 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a33 a701 a801
  · exact leaf58 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a33 a701 a801
  · exact leaf58 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a33 a701 a801
  · exact leaf59 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a33 a701 a801
  · exact leaf59 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a33 a701 a801
  · exact leaf59 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a33 a701 a801
  · exact leaf59 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a33 a701 a801
  · exact leaf60 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a33 a701 a801
  · exact leaf60 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a33 a701 a801
  · exact leaf60 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a33 a701 a801
  · exact leaf60 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a33 a701 a801
  · exact leaf61 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a33 a701 a801
  · exact leaf61 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a33 a701 a801
  · exact leaf61 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a33 a701 a801
  · exact leaf61 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a33 a701 a801
  · exact leaf62 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a33 a701 a801
  · exact leaf62 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a33 a701 a801
  · exact leaf63 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a33 a701 a801
  · exact leaf64 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a33 a701 a801
  · exact leaf65 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a33 a701 a801
  · exact leaf65 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a33 a701 a801
  · exact leaf63 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a33 a701 a801
  · exact leaf64 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a33 a701 a801
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.jointCrossPass6412
