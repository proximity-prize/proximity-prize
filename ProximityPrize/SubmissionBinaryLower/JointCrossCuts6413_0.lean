import ProximityPrize.SubmissionBinaryLower.JointCrossPreds6412
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.jointCrossPass6412
set_option autoImplicit false
private theorem cut_0_0 (x : ℕ→ℚ) (h0 : B6412DirectRaw.Predicate2 x) (h1 : B6412DirectRaw.Predicate4 x) (h2 : B6412DirectRaw.Predicate5 x) (h3 : B6412DirectRaw.Predicate6 x) (h4 : B6412DirectRaw.Predicate7 x) (h5 : P107 x) (h6 : alphaNonzeroCrossJoint6412.Predicate18 x) : False := by unfold B6412DirectRaw.Predicate2 at h0; unfold B6412DirectRaw.Predicate4 at h1; unfold B6412DirectRaw.Predicate5 at h2; unfold B6412DirectRaw.Predicate6 at h3; unfold B6412DirectRaw.Predicate7 at h4; unfold P107 at h5; unfold alphaNonzeroCrossJoint6412.Predicate18 at h6; linarith only [h0,h1,h2,h3,h4,h5,h6]
private theorem cut_0_1 (x : ℕ→ℚ) (h0 : B6412DirectRaw.Predicate2 x) (h1 : B6412DirectRaw.Predicate4 x) (h2 : B6412DirectRaw.Predicate5 x) (h3 : B6412DirectRaw.Predicate6 x) (h4 : B6412DirectRaw.Predicate7 x) (h5 : P107 x) (h6 : alphaNonzeroCrossJoint6412.Predicate26 x) : False := by unfold B6412DirectRaw.Predicate2 at h0; unfold B6412DirectRaw.Predicate4 at h1; unfold B6412DirectRaw.Predicate5 at h2; unfold B6412DirectRaw.Predicate6 at h3; unfold B6412DirectRaw.Predicate7 at h4; unfold P107 at h5; unfold alphaNonzeroCrossJoint6412.Predicate26 at h6; linarith only [h0,h1,h2,h3,h4,h5,h6]
private theorem cut_0_2 (x : ℕ→ℚ) (h0 : B6412DirectRaw.Predicate0 x) (h1 : B6412DirectRaw.Predicate2 x) (h2 : B6412DirectRaw.Predicate4 x) (h3 : B6412DirectRaw.Predicate5 x) (h4 : P107 x) (h5 : P701 x) (h6 : alphaNonzeroCrossJoint6412.Predicate27 x) (h7 : P800 x) : False := by unfold B6412DirectRaw.Predicate0 at h0; unfold B6412DirectRaw.Predicate2 at h1; unfold B6412DirectRaw.Predicate4 at h2; unfold B6412DirectRaw.Predicate5 at h3; unfold P107 at h4; unfold P701 at h5; unfold alphaNonzeroCrossJoint6412.Predicate27 at h6; unfold P800 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem cut_0_3 (x : ℕ→ℚ) (h0 : B6412DirectRaw.Predicate0 x) (h1 : B6412DirectRaw.Predicate2 x) (h2 : B6412DirectRaw.Predicate4 x) (h3 : B6412DirectRaw.Predicate5 x) (h4 : P107 x) (h5 : P701 x) (h6 : alphaNonzeroCrossJoint6412.Predicate28 x) (h7 : P800 x) : False := by unfold B6412DirectRaw.Predicate0 at h0; unfold B6412DirectRaw.Predicate2 at h1; unfold B6412DirectRaw.Predicate4 at h2; unfold B6412DirectRaw.Predicate5 at h3; unfold P107 at h4; unfold P701 at h5; unfold alphaNonzeroCrossJoint6412.Predicate28 at h6; unfold P800 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem cut_0_4 (x : ℕ→ℚ) (h0 : B6412DirectRaw.Predicate0 x) (h1 : B6412DirectRaw.Predicate2 x) (h2 : B6412DirectRaw.Predicate4 x) (h3 : B6412DirectRaw.Predicate5 x) (h4 : P107 x) (h5 : P701 x) (h6 : alphaNonzeroCrossJoint6412.Predicate29 x) (h7 : P800 x) : False := by unfold B6412DirectRaw.Predicate0 at h0; unfold B6412DirectRaw.Predicate2 at h1; unfold B6412DirectRaw.Predicate4 at h2; unfold B6412DirectRaw.Predicate5 at h3; unfold P107 at h4; unfold P701 at h5; unfold alphaNonzeroCrossJoint6412.Predicate29 at h6; unfold P800 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem cut_0_5 (x : ℕ→ℚ) (h0 : B6412DirectRaw.Predicate0 x) (h1 : B6412DirectRaw.Predicate2 x) (h2 : B6412DirectRaw.Predicate4 x) (h3 : B6412DirectRaw.Predicate5 x) (h4 : P107 x) (h5 : P701 x) (h6 : alphaNonzeroCrossJoint6412.Predicate30 x) (h7 : P800 x) : False := by unfold B6412DirectRaw.Predicate0 at h0; unfold B6412DirectRaw.Predicate2 at h1; unfold B6412DirectRaw.Predicate4 at h2; unfold B6412DirectRaw.Predicate5 at h3; unfold P107 at h4; unfold P701 at h5; unfold alphaNonzeroCrossJoint6412.Predicate30 at h6; unfold P800 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
theorem close_0 (x : ℕ→ℚ) (src : B6412DirectRaw.NativeRows x)
    (p0 : alphaNonzeroCrossJoint6412.PriceFailure x)
    (p1 : B6412DirectRaw.CompanionUpper x) (p2 : B6412DirectRaw.FourthUpper x)
    (p3 : B6412DirectRaw.PolarUpper x) (p4 : B6412DirectRaw.SecondPlaneUpper x)
    (a102 : P102 x) (a107 : P107 x) (a701 : P701 x) : ¬P800 x := by
  intro hsh
  rcases p0 with c0|c0|c0|c0|c0|c0 <;> rcases p1 with c1|c1 <;> rcases p2 with c2|c2|c2 <;> rcases p3 with c3|c3 <;> rcases p4 with c4|c4
  · exact cut_0_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_0_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_0_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
private theorem cut_1_0 (x : ℕ→ℚ) (h0 : B6412DirectRaw.Predicate2 x) (h1 : B6412DirectRaw.Predicate4 x) (h2 : B6412DirectRaw.Predicate5 x) (h3 : B6412DirectRaw.Predicate6 x) (h4 : B6412DirectRaw.Predicate7 x) (h5 : P107 x) (h6 : alphaNonzeroCrossJoint6412.Predicate18 x) : False := by unfold B6412DirectRaw.Predicate2 at h0; unfold B6412DirectRaw.Predicate4 at h1; unfold B6412DirectRaw.Predicate5 at h2; unfold B6412DirectRaw.Predicate6 at h3; unfold B6412DirectRaw.Predicate7 at h4; unfold P107 at h5; unfold alphaNonzeroCrossJoint6412.Predicate18 at h6; linarith only [h0,h1,h2,h3,h4,h5,h6]
private theorem cut_1_1 (x : ℕ→ℚ) (h0 : B6412DirectRaw.Predicate2 x) (h1 : B6412DirectRaw.Predicate4 x) (h2 : B6412DirectRaw.Predicate5 x) (h3 : B6412DirectRaw.Predicate6 x) (h4 : B6412DirectRaw.Predicate7 x) (h5 : P107 x) (h6 : alphaNonzeroCrossJoint6412.Predicate26 x) : False := by unfold B6412DirectRaw.Predicate2 at h0; unfold B6412DirectRaw.Predicate4 at h1; unfold B6412DirectRaw.Predicate5 at h2; unfold B6412DirectRaw.Predicate6 at h3; unfold B6412DirectRaw.Predicate7 at h4; unfold P107 at h5; unfold alphaNonzeroCrossJoint6412.Predicate26 at h6; linarith only [h0,h1,h2,h3,h4,h5,h6]
private theorem cut_1_2 (x : ℕ→ℚ) (h0 : B6412DirectRaw.Predicate0 x) (h1 : B6412DirectRaw.Predicate2 x) (h2 : B6412DirectRaw.Predicate4 x) (h3 : B6412DirectRaw.Predicate5 x) (h4 : P107 x) (h5 : P701 x) (h6 : alphaNonzeroCrossJoint6412.Predicate27 x) (h7 : P801 x) : False := by unfold B6412DirectRaw.Predicate0 at h0; unfold B6412DirectRaw.Predicate2 at h1; unfold B6412DirectRaw.Predicate4 at h2; unfold B6412DirectRaw.Predicate5 at h3; unfold P107 at h4; unfold P701 at h5; unfold alphaNonzeroCrossJoint6412.Predicate27 at h6; unfold P801 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem cut_1_3 (x : ℕ→ℚ) (h0 : B6412DirectRaw.Predicate0 x) (h1 : B6412DirectRaw.Predicate2 x) (h2 : B6412DirectRaw.Predicate4 x) (h3 : B6412DirectRaw.Predicate5 x) (h4 : P107 x) (h5 : P701 x) (h6 : alphaNonzeroCrossJoint6412.Predicate28 x) (h7 : P801 x) : False := by unfold B6412DirectRaw.Predicate0 at h0; unfold B6412DirectRaw.Predicate2 at h1; unfold B6412DirectRaw.Predicate4 at h2; unfold B6412DirectRaw.Predicate5 at h3; unfold P107 at h4; unfold P701 at h5; unfold alphaNonzeroCrossJoint6412.Predicate28 at h6; unfold P801 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem cut_1_4 (x : ℕ→ℚ) (h0 : B6412DirectRaw.Predicate0 x) (h1 : B6412DirectRaw.Predicate2 x) (h2 : B6412DirectRaw.Predicate4 x) (h3 : B6412DirectRaw.Predicate5 x) (h4 : P107 x) (h5 : P701 x) (h6 : alphaNonzeroCrossJoint6412.Predicate29 x) (h7 : P801 x) : False := by unfold B6412DirectRaw.Predicate0 at h0; unfold B6412DirectRaw.Predicate2 at h1; unfold B6412DirectRaw.Predicate4 at h2; unfold B6412DirectRaw.Predicate5 at h3; unfold P107 at h4; unfold P701 at h5; unfold alphaNonzeroCrossJoint6412.Predicate29 at h6; unfold P801 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem cut_1_5 (x : ℕ→ℚ) (h0 : B6412DirectRaw.Predicate0 x) (h1 : B6412DirectRaw.Predicate2 x) (h2 : B6412DirectRaw.Predicate4 x) (h3 : B6412DirectRaw.Predicate5 x) (h4 : P107 x) (h5 : P701 x) (h6 : alphaNonzeroCrossJoint6412.Predicate30 x) (h7 : P801 x) : False := by unfold B6412DirectRaw.Predicate0 at h0; unfold B6412DirectRaw.Predicate2 at h1; unfold B6412DirectRaw.Predicate4 at h2; unfold B6412DirectRaw.Predicate5 at h3; unfold P107 at h4; unfold P701 at h5; unfold alphaNonzeroCrossJoint6412.Predicate30 at h6; unfold P801 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
theorem close_1 (x : ℕ→ℚ) (src : B6412DirectRaw.NativeRows x)
    (p0 : alphaNonzeroCrossJoint6412.PriceFailure x)
    (p1 : B6412DirectRaw.CompanionUpper x) (p2 : B6412DirectRaw.FourthUpper x)
    (p3 : B6412DirectRaw.PolarUpper x) (p4 : B6412DirectRaw.SecondPlaneUpper x)
    (a102 : P102 x) (a107 : P107 x) (a701 : P701 x) : ¬P801 x := by
  intro hsh
  rcases p0 with c0|c0|c0|c0|c0|c0 <;> rcases p1 with c1|c1 <;> rcases p2 with c2|c2|c2 <;> rcases p3 with c3|c3 <;> rcases p4 with c4|c4
  · exact cut_1_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_1_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_2 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_3 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_4 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
  · exact cut_1_5 x src.row0 src.row2 src.row4 src.row5 a107 a701 c0 hsh
private theorem cut_2_0 (x : ℕ→ℚ) (h0 : B6412DirectRaw.Predicate2 x) (h1 : B6412DirectRaw.Predicate4 x) (h2 : B6412DirectRaw.Predicate5 x) (h3 : B6412DirectRaw.Predicate6 x) (h4 : B6412DirectRaw.Predicate7 x) (h5 : P107 x) (h6 : alphaNonzeroCrossJoint6412.Predicate18 x) : False := by unfold B6412DirectRaw.Predicate2 at h0; unfold B6412DirectRaw.Predicate4 at h1; unfold B6412DirectRaw.Predicate5 at h2; unfold B6412DirectRaw.Predicate6 at h3; unfold B6412DirectRaw.Predicate7 at h4; unfold P107 at h5; unfold alphaNonzeroCrossJoint6412.Predicate18 at h6; linarith only [h0,h1,h2,h3,h4,h5,h6]
private theorem cut_2_1 (x : ℕ→ℚ) (h0 : B6412DirectRaw.Predicate2 x) (h1 : B6412DirectRaw.Predicate4 x) (h2 : B6412DirectRaw.Predicate5 x) (h3 : B6412DirectRaw.Predicate6 x) (h4 : B6412DirectRaw.Predicate7 x) (h5 : P107 x) (h6 : alphaNonzeroCrossJoint6412.Predicate26 x) : False := by unfold B6412DirectRaw.Predicate2 at h0; unfold B6412DirectRaw.Predicate4 at h1; unfold B6412DirectRaw.Predicate5 at h2; unfold B6412DirectRaw.Predicate6 at h3; unfold B6412DirectRaw.Predicate7 at h4; unfold P107 at h5; unfold alphaNonzeroCrossJoint6412.Predicate26 at h6; linarith only [h0,h1,h2,h3,h4,h5,h6]
private theorem cut_2_2 (x : ℕ→ℚ) (h0 : B6412DirectRaw.Predicate0 x) (h1 : B6412DirectRaw.Predicate2 x) (h2 : B6412DirectRaw.Predicate4 x) (h3 : B6412DirectRaw.Predicate5 x) (h4 : B6412DirectRaw.Predicate6 x) (h5 : B6412DirectRaw.Predicate8 x) (h6 : B6412DirectRaw.Predicate10 x) (h7 : B6412DirectRaw.Predicate11 x) (h8 : B6412DirectRaw.Predicate13 x) (h9 : B6412DirectRaw.Predicate14 x) (h10 : B6412DirectRaw.Predicate15 x) (h11 : B6412DirectRaw.Predicate17 x) (h12 : B6412DirectRaw.Predicate18 x) (h13 : P107 x) (h14 : P701 x) (h15 : B6412DirectRaw.Predicate20 x) (h16 : B6412DirectRaw.Predicate21 x) (h17 : P802 x) : False := by unfold B6412DirectRaw.Predicate0 at h0; unfold B6412DirectRaw.Predicate2 at h1; unfold B6412DirectRaw.Predicate4 at h2; unfold B6412DirectRaw.Predicate5 at h3; unfold B6412DirectRaw.Predicate6 at h4; unfold B6412DirectRaw.Predicate8 at h5; unfold B6412DirectRaw.Predicate10 at h6; unfold B6412DirectRaw.Predicate11 at h7; unfold B6412DirectRaw.Predicate13 at h8; unfold B6412DirectRaw.Predicate14 at h9; unfold B6412DirectRaw.Predicate15 at h10; unfold B6412DirectRaw.Predicate17 at h11; unfold B6412DirectRaw.Predicate18 at h12; unfold P107 at h13; unfold P701 at h14; unfold B6412DirectRaw.Predicate20 at h15; unfold B6412DirectRaw.Predicate21 at h16; unfold P802 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cut_2_3 (x : ℕ→ℚ) (h0 : B6412DirectRaw.Predicate0 x) (h1 : B6412DirectRaw.Predicate2 x) (h2 : B6412DirectRaw.Predicate4 x) (h3 : B6412DirectRaw.Predicate5 x) (h4 : B6412DirectRaw.Predicate6 x) (h5 : B6412DirectRaw.Predicate8 x) (h6 : B6412DirectRaw.Predicate10 x) (h7 : B6412DirectRaw.Predicate11 x) (h8 : B6412DirectRaw.Predicate13 x) (h9 : B6412DirectRaw.Predicate14 x) (h10 : B6412DirectRaw.Predicate15 x) (h11 : B6412DirectRaw.Predicate17 x) (h12 : B6412DirectRaw.Predicate18 x) (h13 : P107 x) (h14 : P701 x) (h15 : B6412DirectRaw.Predicate20 x) (h16 : B6412DirectRaw.Predicate26 x) (h17 : P802 x) : False := by unfold B6412DirectRaw.Predicate0 at h0; unfold B6412DirectRaw.Predicate2 at h1; unfold B6412DirectRaw.Predicate4 at h2; unfold B6412DirectRaw.Predicate5 at h3; unfold B6412DirectRaw.Predicate6 at h4; unfold B6412DirectRaw.Predicate8 at h5; unfold B6412DirectRaw.Predicate10 at h6; unfold B6412DirectRaw.Predicate11 at h7; unfold B6412DirectRaw.Predicate13 at h8; unfold B6412DirectRaw.Predicate14 at h9; unfold B6412DirectRaw.Predicate15 at h10; unfold B6412DirectRaw.Predicate17 at h11; unfold B6412DirectRaw.Predicate18 at h12; unfold P107 at h13; unfold P701 at h14; unfold B6412DirectRaw.Predicate20 at h15; unfold B6412DirectRaw.Predicate26 at h16; unfold P802 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cut_2_4 (x : ℕ→ℚ) (h0 : B6412DirectRaw.Predicate0 x) (h1 : B6412DirectRaw.Predicate2 x) (h2 : B6412DirectRaw.Predicate4 x) (h3 : B6412DirectRaw.Predicate5 x) (h4 : B6412DirectRaw.Predicate6 x) (h5 : B6412DirectRaw.Predicate8 x) (h6 : B6412DirectRaw.Predicate9 x) (h7 : B6412DirectRaw.Predicate10 x) (h8 : B6412DirectRaw.Predicate11 x) (h9 : B6412DirectRaw.Predicate13 x) (h10 : B6412DirectRaw.Predicate14 x) (h11 : B6412DirectRaw.Predicate15 x) (h12 : B6412DirectRaw.Predicate17 x) (h13 : B6412DirectRaw.Predicate18 x) (h14 : P107 x) (h15 : P701 x) (h16 : B6412DirectRaw.Predicate20 x) (h17 : B6412DirectRaw.Predicate27 x) (h18 : P802 x) : False := by unfold B6412DirectRaw.Predicate0 at h0; unfold B6412DirectRaw.Predicate2 at h1; unfold B6412DirectRaw.Predicate4 at h2; unfold B6412DirectRaw.Predicate5 at h3; unfold B6412DirectRaw.Predicate6 at h4; unfold B6412DirectRaw.Predicate8 at h5; unfold B6412DirectRaw.Predicate9 at h6; unfold B6412DirectRaw.Predicate10 at h7; unfold B6412DirectRaw.Predicate11 at h8; unfold B6412DirectRaw.Predicate13 at h9; unfold B6412DirectRaw.Predicate14 at h10; unfold B6412DirectRaw.Predicate15 at h11; unfold B6412DirectRaw.Predicate17 at h12; unfold B6412DirectRaw.Predicate18 at h13; unfold P107 at h14; unfold P701 at h15; unfold B6412DirectRaw.Predicate20 at h16; unfold B6412DirectRaw.Predicate27 at h17; unfold P802 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cut_2_5 (x : ℕ→ℚ) (h0 : B6412DirectRaw.Predicate0 x) (h1 : B6412DirectRaw.Predicate2 x) (h2 : B6412DirectRaw.Predicate4 x) (h3 : B6412DirectRaw.Predicate5 x) (h4 : B6412DirectRaw.Predicate6 x) (h5 : B6412DirectRaw.Predicate8 x) (h6 : B6412DirectRaw.Predicate10 x) (h7 : B6412DirectRaw.Predicate11 x) (h8 : B6412DirectRaw.Predicate12 x) (h9 : B6412DirectRaw.Predicate13 x) (h10 : B6412DirectRaw.Predicate14 x) (h11 : B6412DirectRaw.Predicate15 x) (h12 : B6412DirectRaw.Predicate17 x) (h13 : B6412DirectRaw.Predicate18 x) (h14 : P107 x) (h15 : P701 x) (h16 : B6412DirectRaw.Predicate28 x) (h17 : B6412DirectRaw.Predicate21 x) (h18 : P802 x) : False := by unfold B6412DirectRaw.Predicate0 at h0; unfold B6412DirectRaw.Predicate2 at h1; unfold B6412DirectRaw.Predicate4 at h2; unfold B6412DirectRaw.Predicate5 at h3; unfold B6412DirectRaw.Predicate6 at h4; unfold B6412DirectRaw.Predicate8 at h5; unfold B6412DirectRaw.Predicate10 at h6; unfold B6412DirectRaw.Predicate11 at h7; unfold B6412DirectRaw.Predicate12 at h8; unfold B6412DirectRaw.Predicate13 at h9; unfold B6412DirectRaw.Predicate14 at h10; unfold B6412DirectRaw.Predicate15 at h11; unfold B6412DirectRaw.Predicate17 at h12; unfold B6412DirectRaw.Predicate18 at h13; unfold P107 at h14; unfold P701 at h15; unfold B6412DirectRaw.Predicate28 at h16; unfold B6412DirectRaw.Predicate21 at h17; unfold P802 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cut_2_6 (x : ℕ→ℚ) (h0 : B6412DirectRaw.Predicate0 x) (h1 : B6412DirectRaw.Predicate2 x) (h2 : B6412DirectRaw.Predicate4 x) (h3 : B6412DirectRaw.Predicate5 x) (h4 : B6412DirectRaw.Predicate6 x) (h5 : B6412DirectRaw.Predicate8 x) (h6 : B6412DirectRaw.Predicate10 x) (h7 : B6412DirectRaw.Predicate11 x) (h8 : B6412DirectRaw.Predicate13 x) (h9 : B6412DirectRaw.Predicate14 x) (h10 : B6412DirectRaw.Predicate15 x) (h11 : B6412DirectRaw.Predicate17 x) (h12 : B6412DirectRaw.Predicate18 x) (h13 : P107 x) (h14 : P701 x) (h15 : B6412DirectRaw.Predicate28 x) (h16 : B6412DirectRaw.Predicate26 x) (h17 : B6412DirectRaw.Predicate22 x) (h18 : P802 x) : False := by unfold B6412DirectRaw.Predicate0 at h0; unfold B6412DirectRaw.Predicate2 at h1; unfold B6412DirectRaw.Predicate4 at h2; unfold B6412DirectRaw.Predicate5 at h3; unfold B6412DirectRaw.Predicate6 at h4; unfold B6412DirectRaw.Predicate8 at h5; unfold B6412DirectRaw.Predicate10 at h6; unfold B6412DirectRaw.Predicate11 at h7; unfold B6412DirectRaw.Predicate13 at h8; unfold B6412DirectRaw.Predicate14 at h9; unfold B6412DirectRaw.Predicate15 at h10; unfold B6412DirectRaw.Predicate17 at h11; unfold B6412DirectRaw.Predicate18 at h12; unfold P107 at h13; unfold P701 at h14; unfold B6412DirectRaw.Predicate28 at h15; unfold B6412DirectRaw.Predicate26 at h16; unfold B6412DirectRaw.Predicate22 at h17; unfold P802 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cut_2_7 (x : ℕ→ℚ) (h0 : B6412DirectRaw.Predicate0 x) (h1 : B6412DirectRaw.Predicate2 x) (h2 : B6412DirectRaw.Predicate4 x) (h3 : B6412DirectRaw.Predicate5 x) (h4 : B6412DirectRaw.Predicate6 x) (h5 : B6412DirectRaw.Predicate8 x) (h6 : B6412DirectRaw.Predicate11 x) (h7 : B6412DirectRaw.Predicate12 x) (h8 : B6412DirectRaw.Predicate13 x) (h9 : B6412DirectRaw.Predicate16 x) (h10 : B6412DirectRaw.Predicate17 x) (h11 : B6412DirectRaw.Predicate18 x) (h12 : P107 x) (h13 : P701 x) (h14 : B6412DirectRaw.Predicate28 x) (h15 : B6412DirectRaw.Predicate25 x) (h16 : B6412DirectRaw.Predicate23 x) (h17 : P802 x) : False := by unfold B6412DirectRaw.Predicate0 at h0; unfold B6412DirectRaw.Predicate2 at h1; unfold B6412DirectRaw.Predicate4 at h2; unfold B6412DirectRaw.Predicate5 at h3; unfold B6412DirectRaw.Predicate6 at h4; unfold B6412DirectRaw.Predicate8 at h5; unfold B6412DirectRaw.Predicate11 at h6; unfold B6412DirectRaw.Predicate12 at h7; unfold B6412DirectRaw.Predicate13 at h8; unfold B6412DirectRaw.Predicate16 at h9; unfold B6412DirectRaw.Predicate17 at h10; unfold B6412DirectRaw.Predicate18 at h11; unfold P107 at h12; unfold P701 at h13; unfold B6412DirectRaw.Predicate28 at h14; unfold B6412DirectRaw.Predicate25 at h15; unfold B6412DirectRaw.Predicate23 at h16; unfold P802 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cut_2_8 (x : ℕ→ℚ) (h0 : B6412DirectRaw.Predicate0 x) (h1 : B6412DirectRaw.Predicate2 x) (h2 : B6412DirectRaw.Predicate4 x) (h3 : B6412DirectRaw.Predicate5 x) (h4 : B6412DirectRaw.Predicate6 x) (h5 : B6412DirectRaw.Predicate8 x) (h6 : B6412DirectRaw.Predicate11 x) (h7 : B6412DirectRaw.Predicate12 x) (h8 : B6412DirectRaw.Predicate13 x) (h9 : B6412DirectRaw.Predicate16 x) (h10 : B6412DirectRaw.Predicate17 x) (h11 : B6412DirectRaw.Predicate18 x) (h12 : P107 x) (h13 : P701 x) (h14 : B6412DirectRaw.Predicate28 x) (h15 : B6412DirectRaw.Predicate25 x) (h16 : B6412DirectRaw.Predicate24 x) (h17 : P802 x) : False := by unfold B6412DirectRaw.Predicate0 at h0; unfold B6412DirectRaw.Predicate2 at h1; unfold B6412DirectRaw.Predicate4 at h2; unfold B6412DirectRaw.Predicate5 at h3; unfold B6412DirectRaw.Predicate6 at h4; unfold B6412DirectRaw.Predicate8 at h5; unfold B6412DirectRaw.Predicate11 at h6; unfold B6412DirectRaw.Predicate12 at h7; unfold B6412DirectRaw.Predicate13 at h8; unfold B6412DirectRaw.Predicate16 at h9; unfold B6412DirectRaw.Predicate17 at h10; unfold B6412DirectRaw.Predicate18 at h11; unfold P107 at h12; unfold P701 at h13; unfold B6412DirectRaw.Predicate28 at h14; unfold B6412DirectRaw.Predicate25 at h15; unfold B6412DirectRaw.Predicate24 at h16; unfold P802 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cut_2_9 (x : ℕ→ℚ) (h0 : B6412DirectRaw.Predicate0 x) (h1 : B6412DirectRaw.Predicate2 x) (h2 : B6412DirectRaw.Predicate4 x) (h3 : B6412DirectRaw.Predicate5 x) (h4 : B6412DirectRaw.Predicate6 x) (h5 : B6412DirectRaw.Predicate8 x) (h6 : B6412DirectRaw.Predicate9 x) (h7 : B6412DirectRaw.Predicate10 x) (h8 : B6412DirectRaw.Predicate11 x) (h9 : B6412DirectRaw.Predicate12 x) (h10 : B6412DirectRaw.Predicate13 x) (h11 : B6412DirectRaw.Predicate14 x) (h12 : B6412DirectRaw.Predicate15 x) (h13 : B6412DirectRaw.Predicate17 x) (h14 : B6412DirectRaw.Predicate18 x) (h15 : P107 x) (h16 : P701 x) (h17 : B6412DirectRaw.Predicate28 x) (h18 : B6412DirectRaw.Predicate27 x) (h19 : P802 x) : False := by unfold B6412DirectRaw.Predicate0 at h0; unfold B6412DirectRaw.Predicate2 at h1; unfold B6412DirectRaw.Predicate4 at h2; unfold B6412DirectRaw.Predicate5 at h3; unfold B6412DirectRaw.Predicate6 at h4; unfold B6412DirectRaw.Predicate8 at h5; unfold B6412DirectRaw.Predicate9 at h6; unfold B6412DirectRaw.Predicate10 at h7; unfold B6412DirectRaw.Predicate11 at h8; unfold B6412DirectRaw.Predicate12 at h9; unfold B6412DirectRaw.Predicate13 at h10; unfold B6412DirectRaw.Predicate14 at h11; unfold B6412DirectRaw.Predicate15 at h12; unfold B6412DirectRaw.Predicate17 at h13; unfold B6412DirectRaw.Predicate18 at h14; unfold P107 at h15; unfold P701 at h16; unfold B6412DirectRaw.Predicate28 at h17; unfold B6412DirectRaw.Predicate27 at h18; unfold P802 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
theorem close_2 (x : ℕ→ℚ) (src : B6412DirectRaw.NativeRows x)
    (p0 : alphaNonzeroCrossJoint6412.PriceFailure x)
    (p1 : B6412DirectRaw.CompanionUpper x) (p2 : B6412DirectRaw.FourthUpper x)
    (p3 : B6412DirectRaw.PolarUpper x) (p4 : B6412DirectRaw.SecondPlaneUpper x)
    (a102 : P102 x) (a107 : P107 x) (a701 : P701 x) : ¬P802 x := by
  intro hsh
  rcases p0 with c0|c0|c0|c0|c0|c0 <;> rcases p1 with c1|c1 <;> rcases p2 with c2|c2|c2 <;> rcases p3 with c3|c3 <;> rcases p4 with c4|c4
  · exact cut_2_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_2_2 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_2 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_2 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_2 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_3 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_3 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_3 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_3 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_4 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_4 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_4 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_4 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_5 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_5 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_5 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_5 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_6 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 c3 hsh
  · exact cut_2_6 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 c3 hsh
  · exact cut_2_7 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a107 a701 c1 c3 c4 hsh
  · exact cut_2_8 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a107 a701 c1 c3 c4 hsh
  · exact cut_2_9 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_9 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_7 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a107 a701 c1 c3 c4 hsh
  · exact cut_2_8 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a107 a701 c1 c3 c4 hsh
  · exact cut_2_2 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_2 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_2 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_2 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_3 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_3 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_3 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_3 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_4 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_4 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_4 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_4 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_5 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_5 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_5 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_5 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_6 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 c3 hsh
  · exact cut_2_6 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 c3 hsh
  · exact cut_2_7 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a107 a701 c1 c3 c4 hsh
  · exact cut_2_8 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a107 a701 c1 c3 c4 hsh
  · exact cut_2_9 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_9 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_7 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a107 a701 c1 c3 c4 hsh
  · exact cut_2_8 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a107 a701 c1 c3 c4 hsh
  · exact cut_2_2 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_2 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_2 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_2 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_3 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_3 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_3 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_3 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_4 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_4 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_4 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_4 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_5 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_5 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_5 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_5 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_6 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 c3 hsh
  · exact cut_2_6 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 c3 hsh
  · exact cut_2_7 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a107 a701 c1 c3 c4 hsh
  · exact cut_2_8 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a107 a701 c1 c3 c4 hsh
  · exact cut_2_9 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_9 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_7 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a107 a701 c1 c3 c4 hsh
  · exact cut_2_8 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a107 a701 c1 c3 c4 hsh
  · exact cut_2_2 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_2 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_2 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_2 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_3 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_3 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_3 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_3 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_4 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_4 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_4 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_4 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_5 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_5 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_5 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_5 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_6 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 c3 hsh
  · exact cut_2_6 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 c3 hsh
  · exact cut_2_7 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a107 a701 c1 c3 c4 hsh
  · exact cut_2_8 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a107 a701 c1 c3 c4 hsh
  · exact cut_2_9 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_9 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a107 a701 c1 c2 hsh
  · exact cut_2_7 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a107 a701 c1 c3 c4 hsh
  · exact cut_2_8 x src.row0 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a107 a701 c1 c3 c4 hsh
private theorem cut_3_0 (x : ℕ→ℚ) (h0 : B6412DirectRaw.Predicate2 x) (h1 : B6412DirectRaw.Predicate4 x) (h2 : B6412DirectRaw.Predicate5 x) (h3 : B6412DirectRaw.Predicate6 x) (h4 : B6412DirectRaw.Predicate7 x) (h5 : P107 x) (h6 : alphaNonzeroCrossJoint6412.Predicate18 x) : False := by unfold B6412DirectRaw.Predicate2 at h0; unfold B6412DirectRaw.Predicate4 at h1; unfold B6412DirectRaw.Predicate5 at h2; unfold B6412DirectRaw.Predicate6 at h3; unfold B6412DirectRaw.Predicate7 at h4; unfold P107 at h5; unfold alphaNonzeroCrossJoint6412.Predicate18 at h6; linarith only [h0,h1,h2,h3,h4,h5,h6]
private theorem cut_3_1 (x : ℕ→ℚ) (h0 : B6412DirectRaw.Predicate2 x) (h1 : B6412DirectRaw.Predicate4 x) (h2 : B6412DirectRaw.Predicate5 x) (h3 : B6412DirectRaw.Predicate6 x) (h4 : B6412DirectRaw.Predicate7 x) (h5 : P107 x) (h6 : alphaNonzeroCrossJoint6412.Predicate26 x) : False := by unfold B6412DirectRaw.Predicate2 at h0; unfold B6412DirectRaw.Predicate4 at h1; unfold B6412DirectRaw.Predicate5 at h2; unfold B6412DirectRaw.Predicate6 at h3; unfold B6412DirectRaw.Predicate7 at h4; unfold P107 at h5; unfold alphaNonzeroCrossJoint6412.Predicate26 at h6; linarith only [h0,h1,h2,h3,h4,h5,h6]
private theorem cut_3_2 (x : ℕ→ℚ) (h0 : B6412DirectRaw.Predicate0 x) (h1 : B6412DirectRaw.Predicate1 x) (h2 : B6412DirectRaw.Predicate2 x) (h3 : B6412DirectRaw.Predicate4 x) (h4 : B6412DirectRaw.Predicate5 x) (h5 : B6412DirectRaw.Predicate6 x) (h6 : B6412DirectRaw.Predicate8 x) (h7 : B6412DirectRaw.Predicate10 x) (h8 : B6412DirectRaw.Predicate11 x) (h9 : B6412DirectRaw.Predicate13 x) (h10 : B6412DirectRaw.Predicate14 x) (h11 : B6412DirectRaw.Predicate15 x) (h12 : B6412DirectRaw.Predicate17 x) (h13 : B6412DirectRaw.Predicate18 x) (h14 : P701 x) (h15 : B6412DirectRaw.Predicate20 x) (h16 : B6412DirectRaw.Predicate21 x) (h17 : P803 x) : False := by unfold B6412DirectRaw.Predicate0 at h0; unfold B6412DirectRaw.Predicate1 at h1; unfold B6412DirectRaw.Predicate2 at h2; unfold B6412DirectRaw.Predicate4 at h3; unfold B6412DirectRaw.Predicate5 at h4; unfold B6412DirectRaw.Predicate6 at h5; unfold B6412DirectRaw.Predicate8 at h6; unfold B6412DirectRaw.Predicate10 at h7; unfold B6412DirectRaw.Predicate11 at h8; unfold B6412DirectRaw.Predicate13 at h9; unfold B6412DirectRaw.Predicate14 at h10; unfold B6412DirectRaw.Predicate15 at h11; unfold B6412DirectRaw.Predicate17 at h12; unfold B6412DirectRaw.Predicate18 at h13; unfold P701 at h14; unfold B6412DirectRaw.Predicate20 at h15; unfold B6412DirectRaw.Predicate21 at h16; unfold P803 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cut_3_3 (x : ℕ→ℚ) (h0 : B6412DirectRaw.Predicate0 x) (h1 : B6412DirectRaw.Predicate1 x) (h2 : B6412DirectRaw.Predicate2 x) (h3 : B6412DirectRaw.Predicate4 x) (h4 : B6412DirectRaw.Predicate5 x) (h5 : B6412DirectRaw.Predicate6 x) (h6 : B6412DirectRaw.Predicate8 x) (h7 : B6412DirectRaw.Predicate10 x) (h8 : B6412DirectRaw.Predicate11 x) (h9 : B6412DirectRaw.Predicate13 x) (h10 : B6412DirectRaw.Predicate14 x) (h11 : B6412DirectRaw.Predicate15 x) (h12 : B6412DirectRaw.Predicate17 x) (h13 : B6412DirectRaw.Predicate18 x) (h14 : P701 x) (h15 : B6412DirectRaw.Predicate20 x) (h16 : B6412DirectRaw.Predicate26 x) (h17 : P803 x) : False := by unfold B6412DirectRaw.Predicate0 at h0; unfold B6412DirectRaw.Predicate1 at h1; unfold B6412DirectRaw.Predicate2 at h2; unfold B6412DirectRaw.Predicate4 at h3; unfold B6412DirectRaw.Predicate5 at h4; unfold B6412DirectRaw.Predicate6 at h5; unfold B6412DirectRaw.Predicate8 at h6; unfold B6412DirectRaw.Predicate10 at h7; unfold B6412DirectRaw.Predicate11 at h8; unfold B6412DirectRaw.Predicate13 at h9; unfold B6412DirectRaw.Predicate14 at h10; unfold B6412DirectRaw.Predicate15 at h11; unfold B6412DirectRaw.Predicate17 at h12; unfold B6412DirectRaw.Predicate18 at h13; unfold P701 at h14; unfold B6412DirectRaw.Predicate20 at h15; unfold B6412DirectRaw.Predicate26 at h16; unfold P803 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cut_3_4 (x : ℕ→ℚ) (h0 : B6412DirectRaw.Predicate0 x) (h1 : B6412DirectRaw.Predicate1 x) (h2 : B6412DirectRaw.Predicate2 x) (h3 : B6412DirectRaw.Predicate4 x) (h4 : B6412DirectRaw.Predicate5 x) (h5 : B6412DirectRaw.Predicate6 x) (h6 : B6412DirectRaw.Predicate8 x) (h7 : B6412DirectRaw.Predicate9 x) (h8 : B6412DirectRaw.Predicate10 x) (h9 : B6412DirectRaw.Predicate11 x) (h10 : B6412DirectRaw.Predicate13 x) (h11 : B6412DirectRaw.Predicate14 x) (h12 : B6412DirectRaw.Predicate15 x) (h13 : B6412DirectRaw.Predicate17 x) (h14 : B6412DirectRaw.Predicate18 x) (h15 : P701 x) (h16 : B6412DirectRaw.Predicate20 x) (h17 : B6412DirectRaw.Predicate27 x) (h18 : P803 x) : False := by unfold B6412DirectRaw.Predicate0 at h0; unfold B6412DirectRaw.Predicate1 at h1; unfold B6412DirectRaw.Predicate2 at h2; unfold B6412DirectRaw.Predicate4 at h3; unfold B6412DirectRaw.Predicate5 at h4; unfold B6412DirectRaw.Predicate6 at h5; unfold B6412DirectRaw.Predicate8 at h6; unfold B6412DirectRaw.Predicate9 at h7; unfold B6412DirectRaw.Predicate10 at h8; unfold B6412DirectRaw.Predicate11 at h9; unfold B6412DirectRaw.Predicate13 at h10; unfold B6412DirectRaw.Predicate14 at h11; unfold B6412DirectRaw.Predicate15 at h12; unfold B6412DirectRaw.Predicate17 at h13; unfold B6412DirectRaw.Predicate18 at h14; unfold P701 at h15; unfold B6412DirectRaw.Predicate20 at h16; unfold B6412DirectRaw.Predicate27 at h17; unfold P803 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cut_3_5 (x : ℕ→ℚ) (h0 : B6412DirectRaw.Predicate0 x) (h1 : B6412DirectRaw.Predicate1 x) (h2 : B6412DirectRaw.Predicate2 x) (h3 : B6412DirectRaw.Predicate4 x) (h4 : B6412DirectRaw.Predicate5 x) (h5 : B6412DirectRaw.Predicate6 x) (h6 : B6412DirectRaw.Predicate8 x) (h7 : B6412DirectRaw.Predicate10 x) (h8 : B6412DirectRaw.Predicate11 x) (h9 : B6412DirectRaw.Predicate12 x) (h10 : B6412DirectRaw.Predicate13 x) (h11 : B6412DirectRaw.Predicate14 x) (h12 : B6412DirectRaw.Predicate15 x) (h13 : B6412DirectRaw.Predicate17 x) (h14 : B6412DirectRaw.Predicate18 x) (h15 : P701 x) (h16 : B6412DirectRaw.Predicate28 x) (h17 : B6412DirectRaw.Predicate21 x) (h18 : P803 x) : False := by unfold B6412DirectRaw.Predicate0 at h0; unfold B6412DirectRaw.Predicate1 at h1; unfold B6412DirectRaw.Predicate2 at h2; unfold B6412DirectRaw.Predicate4 at h3; unfold B6412DirectRaw.Predicate5 at h4; unfold B6412DirectRaw.Predicate6 at h5; unfold B6412DirectRaw.Predicate8 at h6; unfold B6412DirectRaw.Predicate10 at h7; unfold B6412DirectRaw.Predicate11 at h8; unfold B6412DirectRaw.Predicate12 at h9; unfold B6412DirectRaw.Predicate13 at h10; unfold B6412DirectRaw.Predicate14 at h11; unfold B6412DirectRaw.Predicate15 at h12; unfold B6412DirectRaw.Predicate17 at h13; unfold B6412DirectRaw.Predicate18 at h14; unfold P701 at h15; unfold B6412DirectRaw.Predicate28 at h16; unfold B6412DirectRaw.Predicate21 at h17; unfold P803 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cut_3_6 (x : ℕ→ℚ) (h0 : B6412DirectRaw.Predicate0 x) (h1 : B6412DirectRaw.Predicate1 x) (h2 : B6412DirectRaw.Predicate2 x) (h3 : B6412DirectRaw.Predicate4 x) (h4 : B6412DirectRaw.Predicate5 x) (h5 : B6412DirectRaw.Predicate6 x) (h6 : B6412DirectRaw.Predicate8 x) (h7 : B6412DirectRaw.Predicate10 x) (h8 : B6412DirectRaw.Predicate11 x) (h9 : B6412DirectRaw.Predicate13 x) (h10 : B6412DirectRaw.Predicate14 x) (h11 : B6412DirectRaw.Predicate15 x) (h12 : B6412DirectRaw.Predicate17 x) (h13 : B6412DirectRaw.Predicate18 x) (h14 : P701 x) (h15 : B6412DirectRaw.Predicate28 x) (h16 : B6412DirectRaw.Predicate26 x) (h17 : B6412DirectRaw.Predicate22 x) (h18 : P803 x) : False := by unfold B6412DirectRaw.Predicate0 at h0; unfold B6412DirectRaw.Predicate1 at h1; unfold B6412DirectRaw.Predicate2 at h2; unfold B6412DirectRaw.Predicate4 at h3; unfold B6412DirectRaw.Predicate5 at h4; unfold B6412DirectRaw.Predicate6 at h5; unfold B6412DirectRaw.Predicate8 at h6; unfold B6412DirectRaw.Predicate10 at h7; unfold B6412DirectRaw.Predicate11 at h8; unfold B6412DirectRaw.Predicate13 at h9; unfold B6412DirectRaw.Predicate14 at h10; unfold B6412DirectRaw.Predicate15 at h11; unfold B6412DirectRaw.Predicate17 at h12; unfold B6412DirectRaw.Predicate18 at h13; unfold P701 at h14; unfold B6412DirectRaw.Predicate28 at h15; unfold B6412DirectRaw.Predicate26 at h16; unfold B6412DirectRaw.Predicate22 at h17; unfold P803 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cut_3_7 (x : ℕ→ℚ) (h0 : B6412DirectRaw.Predicate0 x) (h1 : B6412DirectRaw.Predicate1 x) (h2 : B6412DirectRaw.Predicate2 x) (h3 : B6412DirectRaw.Predicate4 x) (h4 : B6412DirectRaw.Predicate5 x) (h5 : B6412DirectRaw.Predicate6 x) (h6 : B6412DirectRaw.Predicate8 x) (h7 : B6412DirectRaw.Predicate11 x) (h8 : B6412DirectRaw.Predicate12 x) (h9 : B6412DirectRaw.Predicate13 x) (h10 : B6412DirectRaw.Predicate16 x) (h11 : B6412DirectRaw.Predicate17 x) (h12 : B6412DirectRaw.Predicate18 x) (h13 : P701 x) (h14 : B6412DirectRaw.Predicate28 x) (h15 : B6412DirectRaw.Predicate25 x) (h16 : B6412DirectRaw.Predicate23 x) (h17 : P803 x) : False := by unfold B6412DirectRaw.Predicate0 at h0; unfold B6412DirectRaw.Predicate1 at h1; unfold B6412DirectRaw.Predicate2 at h2; unfold B6412DirectRaw.Predicate4 at h3; unfold B6412DirectRaw.Predicate5 at h4; unfold B6412DirectRaw.Predicate6 at h5; unfold B6412DirectRaw.Predicate8 at h6; unfold B6412DirectRaw.Predicate11 at h7; unfold B6412DirectRaw.Predicate12 at h8; unfold B6412DirectRaw.Predicate13 at h9; unfold B6412DirectRaw.Predicate16 at h10; unfold B6412DirectRaw.Predicate17 at h11; unfold B6412DirectRaw.Predicate18 at h12; unfold P701 at h13; unfold B6412DirectRaw.Predicate28 at h14; unfold B6412DirectRaw.Predicate25 at h15; unfold B6412DirectRaw.Predicate23 at h16; unfold P803 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cut_3_8 (x : ℕ→ℚ) (h0 : B6412DirectRaw.Predicate0 x) (h1 : B6412DirectRaw.Predicate1 x) (h2 : B6412DirectRaw.Predicate2 x) (h3 : B6412DirectRaw.Predicate4 x) (h4 : B6412DirectRaw.Predicate5 x) (h5 : B6412DirectRaw.Predicate6 x) (h6 : B6412DirectRaw.Predicate8 x) (h7 : B6412DirectRaw.Predicate11 x) (h8 : B6412DirectRaw.Predicate12 x) (h9 : B6412DirectRaw.Predicate13 x) (h10 : B6412DirectRaw.Predicate16 x) (h11 : B6412DirectRaw.Predicate17 x) (h12 : B6412DirectRaw.Predicate18 x) (h13 : P701 x) (h14 : B6412DirectRaw.Predicate28 x) (h15 : B6412DirectRaw.Predicate25 x) (h16 : B6412DirectRaw.Predicate24 x) (h17 : P803 x) : False := by unfold B6412DirectRaw.Predicate0 at h0; unfold B6412DirectRaw.Predicate1 at h1; unfold B6412DirectRaw.Predicate2 at h2; unfold B6412DirectRaw.Predicate4 at h3; unfold B6412DirectRaw.Predicate5 at h4; unfold B6412DirectRaw.Predicate6 at h5; unfold B6412DirectRaw.Predicate8 at h6; unfold B6412DirectRaw.Predicate11 at h7; unfold B6412DirectRaw.Predicate12 at h8; unfold B6412DirectRaw.Predicate13 at h9; unfold B6412DirectRaw.Predicate16 at h10; unfold B6412DirectRaw.Predicate17 at h11; unfold B6412DirectRaw.Predicate18 at h12; unfold P701 at h13; unfold B6412DirectRaw.Predicate28 at h14; unfold B6412DirectRaw.Predicate25 at h15; unfold B6412DirectRaw.Predicate24 at h16; unfold P803 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cut_3_9 (x : ℕ→ℚ) (h0 : B6412DirectRaw.Predicate0 x) (h1 : B6412DirectRaw.Predicate1 x) (h2 : B6412DirectRaw.Predicate2 x) (h3 : B6412DirectRaw.Predicate4 x) (h4 : B6412DirectRaw.Predicate5 x) (h5 : B6412DirectRaw.Predicate6 x) (h6 : B6412DirectRaw.Predicate8 x) (h7 : B6412DirectRaw.Predicate9 x) (h8 : B6412DirectRaw.Predicate10 x) (h9 : B6412DirectRaw.Predicate11 x) (h10 : B6412DirectRaw.Predicate12 x) (h11 : B6412DirectRaw.Predicate13 x) (h12 : B6412DirectRaw.Predicate14 x) (h13 : B6412DirectRaw.Predicate15 x) (h14 : B6412DirectRaw.Predicate17 x) (h15 : B6412DirectRaw.Predicate18 x) (h16 : P701 x) (h17 : B6412DirectRaw.Predicate28 x) (h18 : B6412DirectRaw.Predicate27 x) (h19 : P803 x) : False := by unfold B6412DirectRaw.Predicate0 at h0; unfold B6412DirectRaw.Predicate1 at h1; unfold B6412DirectRaw.Predicate2 at h2; unfold B6412DirectRaw.Predicate4 at h3; unfold B6412DirectRaw.Predicate5 at h4; unfold B6412DirectRaw.Predicate6 at h5; unfold B6412DirectRaw.Predicate8 at h6; unfold B6412DirectRaw.Predicate9 at h7; unfold B6412DirectRaw.Predicate10 at h8; unfold B6412DirectRaw.Predicate11 at h9; unfold B6412DirectRaw.Predicate12 at h10; unfold B6412DirectRaw.Predicate13 at h11; unfold B6412DirectRaw.Predicate14 at h12; unfold B6412DirectRaw.Predicate15 at h13; unfold B6412DirectRaw.Predicate17 at h14; unfold B6412DirectRaw.Predicate18 at h15; unfold P701 at h16; unfold B6412DirectRaw.Predicate28 at h17; unfold B6412DirectRaw.Predicate27 at h18; unfold P803 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
theorem close_3 (x : ℕ→ℚ) (src : B6412DirectRaw.NativeRows x)
    (p0 : alphaNonzeroCrossJoint6412.PriceFailure x)
    (p1 : B6412DirectRaw.CompanionUpper x) (p2 : B6412DirectRaw.FourthUpper x)
    (p3 : B6412DirectRaw.PolarUpper x) (p4 : B6412DirectRaw.SecondPlaneUpper x)
    (a102 : P102 x) (a107 : P107 x) (a701 : P701 x) : ¬P803 x := by
  intro hsh
  rcases p0 with c0|c0|c0|c0|c0|c0 <;> rcases p1 with c1|c1 <;> rcases p2 with c2|c2|c2 <;> rcases p3 with c3|c3 <;> rcases p4 with c4|c4
  · exact cut_3_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_0 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_1 x src.row2 src.row4 src.row5 src.row6 src.row7 a107 c0
  · exact cut_3_2 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_2 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_2 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_2 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_3 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_3 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_3 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_3 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_4 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_4 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_4 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_4 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_5 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_5 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_5 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_5 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_6 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 c3 hsh
  · exact cut_3_6 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 c3 hsh
  · exact cut_3_7 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a701 c1 c3 c4 hsh
  · exact cut_3_8 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a701 c1 c3 c4 hsh
  · exact cut_3_9 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_9 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_7 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a701 c1 c3 c4 hsh
  · exact cut_3_8 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a701 c1 c3 c4 hsh
  · exact cut_3_2 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_2 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_2 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_2 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_3 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_3 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_3 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_3 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_4 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_4 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_4 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_4 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_5 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_5 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_5 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_5 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_6 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 c3 hsh
  · exact cut_3_6 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 c3 hsh
  · exact cut_3_7 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a701 c1 c3 c4 hsh
  · exact cut_3_8 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a701 c1 c3 c4 hsh
  · exact cut_3_9 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_9 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_7 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a701 c1 c3 c4 hsh
  · exact cut_3_8 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a701 c1 c3 c4 hsh
  · exact cut_3_2 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_2 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_2 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_2 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_3 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_3 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_3 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_3 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_4 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_4 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_4 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_4 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_5 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_5 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_5 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_5 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_6 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 c3 hsh
  · exact cut_3_6 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 c3 hsh
  · exact cut_3_7 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a701 c1 c3 c4 hsh
  · exact cut_3_8 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a701 c1 c3 c4 hsh
  · exact cut_3_9 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_9 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_7 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a701 c1 c3 c4 hsh
  · exact cut_3_8 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a701 c1 c3 c4 hsh
  · exact cut_3_2 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_2 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_2 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_2 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_3 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_3 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_3 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_3 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_4 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_4 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_4 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_4 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_5 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_5 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_5 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_5 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_6 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 c3 hsh
  · exact cut_3_6 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 c3 hsh
  · exact cut_3_7 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a701 c1 c3 c4 hsh
  · exact cut_3_8 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a701 c1 c3 c4 hsh
  · exact cut_3_9 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_9 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row9 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 a701 c1 c2 hsh
  · exact cut_3_7 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a701 c1 c3 c4 hsh
  · exact cut_3_8 x src.row0 src.row1 src.row2 src.row4 src.row5 src.row6 src.row8 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 a701 c1 c3 c4 hsh
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.jointCrossPass6412
