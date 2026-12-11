import ProximityPrize.SubmissionBinaryLower.JointCrossLeaf6412_00
import ProximityPrize.SubmissionBinaryLower.JointCrossLeaf6412_13
import ProximityPrize.SubmissionBinaryLower.JointCrossLeaf6412_14
import ProximityPrize.SubmissionBinaryLower.JointCrossLeaf6412_15
import ProximityPrize.SubmissionBinaryLower.JointCrossLeaf6412_16
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.jointCrossPass6412
set_option autoImplicit false
set_option maxHeartbeats 1100000
theorem close2_5 (x : ℕ→ℚ) (src : B6412DirectRaw.NativeRows x) (p0 : alphaNonzeroCrossJoint6412.PriceFailure x) (p1 : B6412DirectRaw.CompanionUpper x) (p2 : B6412DirectRaw.FourthUpper x) (p3 : B6412DirectRaw.PolarUpper x) (p4 : B6412DirectRaw.SecondPlaneUpper x) (a102 : P102 x) (a107 : P107 x) (a701 : P701 x) (a805 : P805 x) : False := by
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
  · exact leaf162 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a30 a701 a805
  · exact leaf162 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a30 a701 a805
  · exact leaf162 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a30 a701 a805
  · exact leaf162 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a30 a701 a805
  · exact leaf163 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a30 a701 a805
  · exact leaf163 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a30 a701 a805
  · exact leaf163 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a30 a701 a805
  · exact leaf163 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a30 a701 a805
  · exact leaf164 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a30 a701 a805
  · exact leaf164 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a30 a701 a805
  · exact leaf164 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a30 a701 a805
  · exact leaf164 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a30 a701 a805
  · exact leaf165 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a30 a701 a805
  · exact leaf165 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a30 a701 a805
  · exact leaf165 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a30 a701 a805
  · exact leaf165 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a30 a701 a805
  · exact leaf166 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a30 a701 a805
  · exact leaf166 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a30 a701 a805
  · exact leaf167 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a30 a701 a805
  · exact leaf168 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a30 a701 a805
  · exact leaf169 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a30 a701 a805
  · exact leaf169 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a30 a701 a805
  · exact leaf167 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a30 a701 a805
  · exact leaf168 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a30 a701 a805
  · exact leaf170 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a31 a701 a805
  · exact leaf170 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a31 a701 a805
  · exact leaf170 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a31 a701 a805
  · exact leaf170 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a31 a701 a805
  · exact leaf171 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a31 a701 a805
  · exact leaf171 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a31 a701 a805
  · exact leaf171 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a31 a701 a805
  · exact leaf171 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a31 a701 a805
  · exact leaf172 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a31 a701 a805
  · exact leaf172 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a31 a701 a805
  · exact leaf172 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a31 a701 a805
  · exact leaf172 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a31 a701 a805
  · exact leaf173 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a31 a701 a805
  · exact leaf173 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a31 a701 a805
  · exact leaf173 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a31 a701 a805
  · exact leaf173 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a31 a701 a805
  · exact leaf174 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a31 a701 a805
  · exact leaf174 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a31 a701 a805
  · exact leaf175 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a31 a701 a805
  · exact leaf176 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a31 a701 a805
  · exact leaf177 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a31 a701 a805
  · exact leaf177 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a31 a701 a805
  · exact leaf175 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a31 a701 a805
  · exact leaf176 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a31 a701 a805
  · exact leaf178 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a32 a701 a805
  · exact leaf178 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a32 a701 a805
  · exact leaf178 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a32 a701 a805
  · exact leaf178 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a32 a701 a805
  · exact leaf179 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a32 a701 a805
  · exact leaf179 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a32 a701 a805
  · exact leaf179 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a32 a701 a805
  · exact leaf179 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a32 a701 a805
  · exact leaf180 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a32 a701 a805
  · exact leaf180 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a32 a701 a805
  · exact leaf180 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a32 a701 a805
  · exact leaf180 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a32 a701 a805
  · exact leaf181 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a32 a701 a805
  · exact leaf181 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a32 a701 a805
  · exact leaf181 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a32 a701 a805
  · exact leaf181 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a32 a701 a805
  · exact leaf182 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a32 a701 a805
  · exact leaf182 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a32 a701 a805
  · exact leaf183 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a32 a701 a805
  · exact leaf184 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a32 a701 a805
  · exact leaf185 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a32 a701 a805
  · exact leaf185 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a32 a701 a805
  · exact leaf183 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a32 a701 a805
  · exact leaf184 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a32 a701 a805
  · exact leaf186 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a33 a701 a805
  · exact leaf186 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a33 a701 a805
  · exact leaf186 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a33 a701 a805
  · exact leaf186 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a21 a33 a701 a805
  · exact leaf187 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a33 a701 a805
  · exact leaf187 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a33 a701 a805
  · exact leaf187 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a33 a701 a805
  · exact leaf187 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a26 a33 a701 a805
  · exact leaf188 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a33 a701 a805
  · exact leaf188 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a33 a701 a805
  · exact leaf188 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a33 a701 a805
  · exact leaf188 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a20 a27 a33 a701 a805
  · exact leaf189 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a33 a701 a805
  · exact leaf189 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a33 a701 a805
  · exact leaf189 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a33 a701 a805
  · exact leaf189 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a21 a28 a33 a701 a805
  · exact leaf190 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a33 a701 a805
  · exact leaf190 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a22 a26 a28 a33 a701 a805
  · exact leaf191 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a33 a701 a805
  · exact leaf192 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a33 a701 a805
  · exact leaf193 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a33 a701 a805
  · exact leaf193 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a27 a28 a33 a701 a805
  · exact leaf191 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a23 a25 a28 a33 a701 a805
  · exact leaf192 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a24 a25 a28 a33 a701 a805
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.jointCrossPass6412
