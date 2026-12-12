import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaTerminalPhysical
import ProximityPrize.SubmissionBinaryLower.BetaKernelTerminalTransportLossRows
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.PXLJointLocatorRowsStrong
def Aux102 (x : ℕ→ℚ) : Prop := 3*x 1+4*x 3≤1048575
def Aux105 (x : ℕ→ℚ) : Prop := 5514427-x 2≤4*x 4+2*x 5-2*x 6
def Aux107 (x : ℕ→ℚ) : Prop := 5420101≤x 2
def Aux109 (x : ℕ→ℚ) : Prop := x 2≤5528231
def LocatorIntercept (x : ℕ→ℚ) : Prop := x 0=1
def LocatorHighCost1 (x : ℕ→ℚ) : Prop := 48*(524288+(x 18-x 19)/2-x 14) ≤ 16*x 10+51*(x 17+x 19)+34*(x 15-2*x 19)+10*(1048576+x 13-x 11-x 10)+(-76)*x 6+50*x 5+70*x 4
def LocatorLargeY (x : ℕ→ℚ) : Prop := 15765≤x 15-2*x 19
private theorem r3cut0 (x : ℕ→ℚ) (h0 : Aux107 x) (h1 : flatWronskianJoint6412.Predicate13 x) (h2 : terminalSmall.Predicate2 x) (h3 : terminalSmall.Predicate4 x) (h4 : terminalSmall.Predicate5 x) (h5 : terminalSmall.Predicate6 x) (h6 : terminalSmall.Predicate7 x) : False := by
  unfold Aux107 at h0
  unfold flatWronskianJoint6412.Predicate13 at h1
  unfold terminalSmall.Predicate2 at h2
  unfold terminalSmall.Predicate4 at h3
  unfold terminalSmall.Predicate5 at h4
  unfold terminalSmall.Predicate6 at h5
  unfold terminalSmall.Predicate7 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]
private theorem r3cut1 (x : ℕ→ℚ) (h0 : Aux107 x) (h1 : flatWronskianJoint6412.Predicate18 x) (h2 : terminalSmall.Predicate2 x) (h3 : terminalSmall.Predicate4 x) (h4 : terminalSmall.Predicate5 x) (h5 : terminalSmall.Predicate6 x) (h6 : terminalSmall.Predicate7 x) : False := by
  unfold Aux107 at h0
  unfold flatWronskianJoint6412.Predicate18 at h1
  unfold terminalSmall.Predicate2 at h2
  unfold terminalSmall.Predicate4 at h3
  unfold terminalSmall.Predicate5 at h4
  unfold terminalSmall.Predicate6 at h5
  unfold terminalSmall.Predicate7 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]
private theorem r3cut2 (x : ℕ→ℚ) (h0 : LocatorHighCost1 x) (h1 : LocatorLargeY x) (h2 : flatWronskianJoint6412.Predicate19 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate1 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate15 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate2 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate32 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate8 x) (h15 : terminalSmall.Predicate9 x) : False := by
  unfold LocatorHighCost1 at h0
  unfold LocatorLargeY at h1
  unfold flatWronskianJoint6412.Predicate19 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate15 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate2 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate32 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate8 at h14
  unfold terminalSmall.Predicate9 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut3 (x : ℕ→ℚ) (h0 : LocatorHighCost1 x) (h1 : LocatorLargeY x) (h2 : flatWronskianJoint6412.Predicate20 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate1 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate15 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate2 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate32 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate8 x) (h15 : terminalSmall.Predicate9 x) : False := by
  unfold LocatorHighCost1 at h0
  unfold LocatorLargeY at h1
  unfold flatWronskianJoint6412.Predicate20 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate15 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate2 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate32 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate8 at h14
  unfold terminalSmall.Predicate9 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut4 (x : ℕ→ℚ) (h0 : LocatorHighCost1 x) (h1 : LocatorLargeY x) (h2 : flatWronskianJoint6412.Predicate21 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate1 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate15 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate2 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate32 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate8 x) (h15 : terminalSmall.Predicate9 x) : False := by
  unfold LocatorHighCost1 at h0
  unfold LocatorLargeY at h1
  unfold flatWronskianJoint6412.Predicate21 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate15 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate2 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate32 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate8 at h14
  unfold terminalSmall.Predicate9 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut5 (x : ℕ→ℚ) (h0 : LocatorHighCost1 x) (h1 : LocatorLargeY x) (h2 : flatWronskianJoint6412.Predicate22 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate1 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate15 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate2 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate32 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate8 x) (h15 : terminalSmall.Predicate9 x) : False := by
  unfold LocatorHighCost1 at h0
  unfold LocatorLargeY at h1
  unfold flatWronskianJoint6412.Predicate22 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate15 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate2 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate32 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate8 at h14
  unfold terminalSmall.Predicate9 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut6 (x : ℕ→ℚ) (h0 : LocatorHighCost1 x) (h1 : LocatorLargeY x) (h2 : flatWronskianJoint6412.Predicate19 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate1 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate14 x) (h9 : terminalSmall.Predicate15 x) (h10 : terminalSmall.Predicate16 x) (h11 : terminalSmall.Predicate2 x) (h12 : terminalSmall.Predicate20 x) (h13 : terminalSmall.Predicate3 x) (h14 : terminalSmall.Predicate33 x) (h15 : terminalSmall.Predicate34 x) (h16 : terminalSmall.Predicate5 x) (h17 : terminalSmall.Predicate9 x) : False := by
  unfold LocatorHighCost1 at h0
  unfold LocatorLargeY at h1
  unfold flatWronskianJoint6412.Predicate19 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate15 at h9
  unfold terminalSmall.Predicate16 at h10
  unfold terminalSmall.Predicate2 at h11
  unfold terminalSmall.Predicate20 at h12
  unfold terminalSmall.Predicate3 at h13
  unfold terminalSmall.Predicate33 at h14
  unfold terminalSmall.Predicate34 at h15
  unfold terminalSmall.Predicate5 at h16
  unfold terminalSmall.Predicate9 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut7 (x : ℕ→ℚ) (h0 : LocatorHighCost1 x) (h1 : LocatorLargeY x) (h2 : flatWronskianJoint6412.Predicate20 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate1 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate14 x) (h9 : terminalSmall.Predicate15 x) (h10 : terminalSmall.Predicate16 x) (h11 : terminalSmall.Predicate2 x) (h12 : terminalSmall.Predicate20 x) (h13 : terminalSmall.Predicate3 x) (h14 : terminalSmall.Predicate33 x) (h15 : terminalSmall.Predicate34 x) (h16 : terminalSmall.Predicate5 x) (h17 : terminalSmall.Predicate9 x) : False := by
  unfold LocatorHighCost1 at h0
  unfold LocatorLargeY at h1
  unfold flatWronskianJoint6412.Predicate20 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate15 at h9
  unfold terminalSmall.Predicate16 at h10
  unfold terminalSmall.Predicate2 at h11
  unfold terminalSmall.Predicate20 at h12
  unfold terminalSmall.Predicate3 at h13
  unfold terminalSmall.Predicate33 at h14
  unfold terminalSmall.Predicate34 at h15
  unfold terminalSmall.Predicate5 at h16
  unfold terminalSmall.Predicate9 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut8 (x : ℕ→ℚ) (h0 : LocatorHighCost1 x) (h1 : LocatorLargeY x) (h2 : flatWronskianJoint6412.Predicate21 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate1 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate14 x) (h9 : terminalSmall.Predicate15 x) (h10 : terminalSmall.Predicate16 x) (h11 : terminalSmall.Predicate2 x) (h12 : terminalSmall.Predicate20 x) (h13 : terminalSmall.Predicate3 x) (h14 : terminalSmall.Predicate33 x) (h15 : terminalSmall.Predicate34 x) (h16 : terminalSmall.Predicate5 x) (h17 : terminalSmall.Predicate9 x) : False := by
  unfold LocatorHighCost1 at h0
  unfold LocatorLargeY at h1
  unfold flatWronskianJoint6412.Predicate21 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate15 at h9
  unfold terminalSmall.Predicate16 at h10
  unfold terminalSmall.Predicate2 at h11
  unfold terminalSmall.Predicate20 at h12
  unfold terminalSmall.Predicate3 at h13
  unfold terminalSmall.Predicate33 at h14
  unfold terminalSmall.Predicate34 at h15
  unfold terminalSmall.Predicate5 at h16
  unfold terminalSmall.Predicate9 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut9 (x : ℕ→ℚ) (h0 : LocatorHighCost1 x) (h1 : LocatorLargeY x) (h2 : flatWronskianJoint6412.Predicate22 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate1 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate14 x) (h9 : terminalSmall.Predicate15 x) (h10 : terminalSmall.Predicate16 x) (h11 : terminalSmall.Predicate2 x) (h12 : terminalSmall.Predicate20 x) (h13 : terminalSmall.Predicate3 x) (h14 : terminalSmall.Predicate33 x) (h15 : terminalSmall.Predicate34 x) (h16 : terminalSmall.Predicate5 x) (h17 : terminalSmall.Predicate9 x) : False := by
  unfold LocatorHighCost1 at h0
  unfold LocatorLargeY at h1
  unfold flatWronskianJoint6412.Predicate22 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate15 at h9
  unfold terminalSmall.Predicate16 at h10
  unfold terminalSmall.Predicate2 at h11
  unfold terminalSmall.Predicate20 at h12
  unfold terminalSmall.Predicate3 at h13
  unfold terminalSmall.Predicate33 at h14
  unfold terminalSmall.Predicate34 at h15
  unfold terminalSmall.Predicate5 at h16
  unfold terminalSmall.Predicate9 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut10 (x : ℕ→ℚ) (h0 : LocatorHighCost1 x) (h1 : LocatorLargeY x) (h2 : flatWronskianJoint6412.Predicate19 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate1 x) (h5 : terminalSmall.Predicate11 x) (h6 : terminalSmall.Predicate12 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate14 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate2 x) (h11 : terminalSmall.Predicate20 x) (h12 : terminalSmall.Predicate3 x) (h13 : terminalSmall.Predicate33 x) (h14 : terminalSmall.Predicate35 x) (h15 : terminalSmall.Predicate5 x) (h16 : terminalSmall.Predicate9 x) : False := by
  unfold LocatorHighCost1 at h0
  unfold LocatorLargeY at h1
  unfold flatWronskianJoint6412.Predicate19 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
  unfold terminalSmall.Predicate11 at h5
  unfold terminalSmall.Predicate12 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate2 at h10
  unfold terminalSmall.Predicate20 at h11
  unfold terminalSmall.Predicate3 at h12
  unfold terminalSmall.Predicate33 at h13
  unfold terminalSmall.Predicate35 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate9 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut11 (x : ℕ→ℚ) (h0 : LocatorHighCost1 x) (h1 : LocatorLargeY x) (h2 : flatWronskianJoint6412.Predicate20 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate1 x) (h5 : terminalSmall.Predicate11 x) (h6 : terminalSmall.Predicate12 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate14 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate2 x) (h11 : terminalSmall.Predicate20 x) (h12 : terminalSmall.Predicate3 x) (h13 : terminalSmall.Predicate33 x) (h14 : terminalSmall.Predicate35 x) (h15 : terminalSmall.Predicate5 x) (h16 : terminalSmall.Predicate9 x) : False := by
  unfold LocatorHighCost1 at h0
  unfold LocatorLargeY at h1
  unfold flatWronskianJoint6412.Predicate20 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
  unfold terminalSmall.Predicate11 at h5
  unfold terminalSmall.Predicate12 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate2 at h10
  unfold terminalSmall.Predicate20 at h11
  unfold terminalSmall.Predicate3 at h12
  unfold terminalSmall.Predicate33 at h13
  unfold terminalSmall.Predicate35 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate9 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut12 (x : ℕ→ℚ) (h0 : LocatorHighCost1 x) (h1 : LocatorLargeY x) (h2 : flatWronskianJoint6412.Predicate21 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate1 x) (h5 : terminalSmall.Predicate11 x) (h6 : terminalSmall.Predicate12 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate14 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate2 x) (h11 : terminalSmall.Predicate20 x) (h12 : terminalSmall.Predicate3 x) (h13 : terminalSmall.Predicate33 x) (h14 : terminalSmall.Predicate35 x) (h15 : terminalSmall.Predicate5 x) (h16 : terminalSmall.Predicate9 x) : False := by
  unfold LocatorHighCost1 at h0
  unfold LocatorLargeY at h1
  unfold flatWronskianJoint6412.Predicate21 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
  unfold terminalSmall.Predicate11 at h5
  unfold terminalSmall.Predicate12 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate2 at h10
  unfold terminalSmall.Predicate20 at h11
  unfold terminalSmall.Predicate3 at h12
  unfold terminalSmall.Predicate33 at h13
  unfold terminalSmall.Predicate35 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate9 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut13 (x : ℕ→ℚ) (h0 : LocatorHighCost1 x) (h1 : LocatorLargeY x) (h2 : flatWronskianJoint6412.Predicate22 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate1 x) (h5 : terminalSmall.Predicate11 x) (h6 : terminalSmall.Predicate12 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate14 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate2 x) (h11 : terminalSmall.Predicate20 x) (h12 : terminalSmall.Predicate3 x) (h13 : terminalSmall.Predicate33 x) (h14 : terminalSmall.Predicate35 x) (h15 : terminalSmall.Predicate5 x) (h16 : terminalSmall.Predicate9 x) : False := by
  unfold LocatorHighCost1 at h0
  unfold LocatorLargeY at h1
  unfold flatWronskianJoint6412.Predicate22 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
  unfold terminalSmall.Predicate11 at h5
  unfold terminalSmall.Predicate12 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate2 at h10
  unfold terminalSmall.Predicate20 at h11
  unfold terminalSmall.Predicate3 at h12
  unfold terminalSmall.Predicate33 at h13
  unfold terminalSmall.Predicate35 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate9 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut14 (x : ℕ→ℚ) (h0 : LocatorHighCost1 x) (h1 : LocatorLargeY x) (h2 : flatWronskianJoint6412.Predicate19 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate1 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate14 x) (h9 : terminalSmall.Predicate15 x) (h10 : terminalSmall.Predicate16 x) (h11 : terminalSmall.Predicate2 x) (h12 : terminalSmall.Predicate24 x) (h13 : terminalSmall.Predicate3 x) (h14 : terminalSmall.Predicate33 x) (h15 : terminalSmall.Predicate34 x) (h16 : terminalSmall.Predicate5 x) (h17 : terminalSmall.Predicate9 x) : False := by
  unfold LocatorHighCost1 at h0
  unfold LocatorLargeY at h1
  unfold flatWronskianJoint6412.Predicate19 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate15 at h9
  unfold terminalSmall.Predicate16 at h10
  unfold terminalSmall.Predicate2 at h11
  unfold terminalSmall.Predicate24 at h12
  unfold terminalSmall.Predicate3 at h13
  unfold terminalSmall.Predicate33 at h14
  unfold terminalSmall.Predicate34 at h15
  unfold terminalSmall.Predicate5 at h16
  unfold terminalSmall.Predicate9 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut15 (x : ℕ→ℚ) (h0 : LocatorHighCost1 x) (h1 : LocatorLargeY x) (h2 : flatWronskianJoint6412.Predicate20 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate1 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate14 x) (h9 : terminalSmall.Predicate15 x) (h10 : terminalSmall.Predicate16 x) (h11 : terminalSmall.Predicate2 x) (h12 : terminalSmall.Predicate24 x) (h13 : terminalSmall.Predicate3 x) (h14 : terminalSmall.Predicate33 x) (h15 : terminalSmall.Predicate34 x) (h16 : terminalSmall.Predicate5 x) (h17 : terminalSmall.Predicate9 x) : False := by
  unfold LocatorHighCost1 at h0
  unfold LocatorLargeY at h1
  unfold flatWronskianJoint6412.Predicate20 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate15 at h9
  unfold terminalSmall.Predicate16 at h10
  unfold terminalSmall.Predicate2 at h11
  unfold terminalSmall.Predicate24 at h12
  unfold terminalSmall.Predicate3 at h13
  unfold terminalSmall.Predicate33 at h14
  unfold terminalSmall.Predicate34 at h15
  unfold terminalSmall.Predicate5 at h16
  unfold terminalSmall.Predicate9 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut16 (x : ℕ→ℚ) (h0 : LocatorHighCost1 x) (h1 : LocatorLargeY x) (h2 : flatWronskianJoint6412.Predicate21 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate1 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate14 x) (h9 : terminalSmall.Predicate15 x) (h10 : terminalSmall.Predicate16 x) (h11 : terminalSmall.Predicate2 x) (h12 : terminalSmall.Predicate24 x) (h13 : terminalSmall.Predicate3 x) (h14 : terminalSmall.Predicate33 x) (h15 : terminalSmall.Predicate34 x) (h16 : terminalSmall.Predicate5 x) (h17 : terminalSmall.Predicate9 x) : False := by
  unfold LocatorHighCost1 at h0
  unfold LocatorLargeY at h1
  unfold flatWronskianJoint6412.Predicate21 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate15 at h9
  unfold terminalSmall.Predicate16 at h10
  unfold terminalSmall.Predicate2 at h11
  unfold terminalSmall.Predicate24 at h12
  unfold terminalSmall.Predicate3 at h13
  unfold terminalSmall.Predicate33 at h14
  unfold terminalSmall.Predicate34 at h15
  unfold terminalSmall.Predicate5 at h16
  unfold terminalSmall.Predicate9 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut17 (x : ℕ→ℚ) (h0 : LocatorHighCost1 x) (h1 : LocatorLargeY x) (h2 : flatWronskianJoint6412.Predicate22 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate1 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate14 x) (h9 : terminalSmall.Predicate15 x) (h10 : terminalSmall.Predicate16 x) (h11 : terminalSmall.Predicate2 x) (h12 : terminalSmall.Predicate24 x) (h13 : terminalSmall.Predicate3 x) (h14 : terminalSmall.Predicate33 x) (h15 : terminalSmall.Predicate34 x) (h16 : terminalSmall.Predicate5 x) (h17 : terminalSmall.Predicate9 x) : False := by
  unfold LocatorHighCost1 at h0
  unfold LocatorLargeY at h1
  unfold flatWronskianJoint6412.Predicate22 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate15 at h9
  unfold terminalSmall.Predicate16 at h10
  unfold terminalSmall.Predicate2 at h11
  unfold terminalSmall.Predicate24 at h12
  unfold terminalSmall.Predicate3 at h13
  unfold terminalSmall.Predicate33 at h14
  unfold terminalSmall.Predicate34 at h15
  unfold terminalSmall.Predicate5 at h16
  unfold terminalSmall.Predicate9 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut18 (x : ℕ→ℚ) (h0 : LocatorHighCost1 x) (h1 : LocatorLargeY x) (h2 : flatWronskianJoint6412.Predicate19 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate1 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate14 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate2 x) (h11 : terminalSmall.Predicate24 x) (h12 : terminalSmall.Predicate3 x) (h13 : terminalSmall.Predicate33 x) (h14 : terminalSmall.Predicate35 x) (h15 : terminalSmall.Predicate5 x) (h16 : terminalSmall.Predicate9 x) : False := by
  unfold LocatorHighCost1 at h0
  unfold LocatorLargeY at h1
  unfold flatWronskianJoint6412.Predicate19 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate2 at h10
  unfold terminalSmall.Predicate24 at h11
  unfold terminalSmall.Predicate3 at h12
  unfold terminalSmall.Predicate33 at h13
  unfold terminalSmall.Predicate35 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate9 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut19 (x : ℕ→ℚ) (h0 : LocatorHighCost1 x) (h1 : LocatorLargeY x) (h2 : flatWronskianJoint6412.Predicate20 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate1 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate14 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate2 x) (h11 : terminalSmall.Predicate24 x) (h12 : terminalSmall.Predicate3 x) (h13 : terminalSmall.Predicate33 x) (h14 : terminalSmall.Predicate35 x) (h15 : terminalSmall.Predicate5 x) (h16 : terminalSmall.Predicate9 x) : False := by
  unfold LocatorHighCost1 at h0
  unfold LocatorLargeY at h1
  unfold flatWronskianJoint6412.Predicate20 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate2 at h10
  unfold terminalSmall.Predicate24 at h11
  unfold terminalSmall.Predicate3 at h12
  unfold terminalSmall.Predicate33 at h13
  unfold terminalSmall.Predicate35 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate9 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut20 (x : ℕ→ℚ) (h0 : LocatorHighCost1 x) (h1 : LocatorLargeY x) (h2 : flatWronskianJoint6412.Predicate21 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate1 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate14 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate2 x) (h11 : terminalSmall.Predicate24 x) (h12 : terminalSmall.Predicate3 x) (h13 : terminalSmall.Predicate33 x) (h14 : terminalSmall.Predicate35 x) (h15 : terminalSmall.Predicate5 x) (h16 : terminalSmall.Predicate9 x) : False := by
  unfold LocatorHighCost1 at h0
  unfold LocatorLargeY at h1
  unfold flatWronskianJoint6412.Predicate21 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate2 at h10
  unfold terminalSmall.Predicate24 at h11
  unfold terminalSmall.Predicate3 at h12
  unfold terminalSmall.Predicate33 at h13
  unfold terminalSmall.Predicate35 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate9 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut21 (x : ℕ→ℚ) (h0 : LocatorHighCost1 x) (h1 : LocatorLargeY x) (h2 : flatWronskianJoint6412.Predicate22 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate1 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate14 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate2 x) (h11 : terminalSmall.Predicate24 x) (h12 : terminalSmall.Predicate3 x) (h13 : terminalSmall.Predicate33 x) (h14 : terminalSmall.Predicate35 x) (h15 : terminalSmall.Predicate5 x) (h16 : terminalSmall.Predicate9 x) : False := by
  unfold LocatorHighCost1 at h0
  unfold LocatorLargeY at h1
  unfold flatWronskianJoint6412.Predicate22 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate2 at h10
  unfold terminalSmall.Predicate24 at h11
  unfold terminalSmall.Predicate3 at h12
  unfold terminalSmall.Predicate33 at h13
  unfold terminalSmall.Predicate35 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate9 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
theorem jointYUpper6416 (x : ℕ→ℚ) (z : TerminalComparisonRows x)
    (rd : terminalTransportLoss.Predicate17 x) (re : terminalTransportLoss.Predicate26 x)
    (rf : terminalTransportLoss.Predicate28 x) (rg : terminalTransportLoss.Predicate1350 x)
    (rh : terminalTransportLoss.Predicate1351 x) (ri : terminalTransportLoss.Predicate1352 x)
    (cost : LocatorHighCost1 x) (a102 : Aux102 x) (a105 : Aux105 x) (a107 : Aux107 x) (a109 : Aux109 x) (price : flatWronskianJoint6412.PriceFailure x)   : x 15-2*x 19 < 15765 := by
  by_contra! extraLayer
  rcases z.first with a0|a0
  · rcases z.shifted with a1|a1
    · rcases z.polar with a2|a2
      · rcases price with a3|a3|a3|a3|a3|a3
        · exact r3cut0 x a107 a3 z.base2 z.base4 z.base5 z.base6 z.base7
        · exact r3cut1 x a107 a3 z.base2 z.base4 z.base5 z.base6 z.base7
        · exact r3cut2 x cost extraLayer a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 z.base3 a1 z.base5 z.base8 z.base9
        · exact r3cut3 x cost extraLayer a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 z.base3 a1 z.base5 z.base8 z.base9
        · exact r3cut4 x cost extraLayer a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 z.base3 a1 z.base5 z.base8 z.base9
        · exact r3cut5 x cost extraLayer a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 z.base3 a1 z.base5 z.base8 z.base9
      · rcases price with a3|a3|a3|a3|a3|a3
        · exact r3cut0 x a107 a3 z.base2 z.base4 z.base5 z.base6 z.base7
        · exact r3cut1 x a107 a3 z.base2 z.base4 z.base5 z.base6 z.base7
        · exact r3cut2 x cost extraLayer a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 z.base3 a1 z.base5 z.base8 z.base9
        · exact r3cut3 x cost extraLayer a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 z.base3 a1 z.base5 z.base8 z.base9
        · exact r3cut4 x cost extraLayer a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 z.base3 a1 z.base5 z.base8 z.base9
        · exact r3cut5 x cost extraLayer a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 z.base3 a1 z.base5 z.base8 z.base9
    · rcases z.polar with a2|a2
      · rcases price with a3|a3|a3|a3|a3|a3
        · exact r3cut0 x a107 a3 z.base2 z.base4 z.base5 z.base6 z.base7
        · exact r3cut1 x a107 a3 z.base2 z.base4 z.base5 z.base6 z.base7
        · exact r3cut6 x cost extraLayer a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 z.base3 a1 a2 z.base5 z.base9
        · exact r3cut7 x cost extraLayer a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 z.base3 a1 a2 z.base5 z.base9
        · exact r3cut8 x cost extraLayer a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 z.base3 a1 a2 z.base5 z.base9
        · exact r3cut9 x cost extraLayer a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 z.base3 a1 a2 z.base5 z.base9
      · rcases price with a3|a3|a3|a3|a3|a3
        · exact r3cut0 x a107 a3 z.base2 z.base4 z.base5 z.base6 z.base7
        · exact r3cut1 x a107 a3 z.base2 z.base4 z.base5 z.base6 z.base7
        · exact r3cut10 x cost extraLayer a3 z.base0 z.base1 z.base11 z.base12 z.base13 z.base14 z.base16 z.base2 a0 z.base3 a1 a2 z.base5 z.base9
        · exact r3cut11 x cost extraLayer a3 z.base0 z.base1 z.base11 z.base12 z.base13 z.base14 z.base16 z.base2 a0 z.base3 a1 a2 z.base5 z.base9
        · exact r3cut12 x cost extraLayer a3 z.base0 z.base1 z.base11 z.base12 z.base13 z.base14 z.base16 z.base2 a0 z.base3 a1 a2 z.base5 z.base9
        · exact r3cut13 x cost extraLayer a3 z.base0 z.base1 z.base11 z.base12 z.base13 z.base14 z.base16 z.base2 a0 z.base3 a1 a2 z.base5 z.base9
  · rcases z.shifted with a1|a1
    · rcases z.polar with a2|a2
      · rcases price with a3|a3|a3|a3|a3|a3
        · exact r3cut0 x a107 a3 z.base2 z.base4 z.base5 z.base6 z.base7
        · exact r3cut1 x a107 a3 z.base2 z.base4 z.base5 z.base6 z.base7
        · exact r3cut2 x cost extraLayer a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 z.base3 a1 z.base5 z.base8 z.base9
        · exact r3cut3 x cost extraLayer a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 z.base3 a1 z.base5 z.base8 z.base9
        · exact r3cut4 x cost extraLayer a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 z.base3 a1 z.base5 z.base8 z.base9
        · exact r3cut5 x cost extraLayer a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 z.base3 a1 z.base5 z.base8 z.base9
      · rcases price with a3|a3|a3|a3|a3|a3
        · exact r3cut0 x a107 a3 z.base2 z.base4 z.base5 z.base6 z.base7
        · exact r3cut1 x a107 a3 z.base2 z.base4 z.base5 z.base6 z.base7
        · exact r3cut2 x cost extraLayer a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 z.base3 a1 z.base5 z.base8 z.base9
        · exact r3cut3 x cost extraLayer a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 z.base3 a1 z.base5 z.base8 z.base9
        · exact r3cut4 x cost extraLayer a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 z.base3 a1 z.base5 z.base8 z.base9
        · exact r3cut5 x cost extraLayer a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 z.base3 a1 z.base5 z.base8 z.base9
    · rcases z.polar with a2|a2
      · rcases price with a3|a3|a3|a3|a3|a3
        · exact r3cut0 x a107 a3 z.base2 z.base4 z.base5 z.base6 z.base7
        · exact r3cut1 x a107 a3 z.base2 z.base4 z.base5 z.base6 z.base7
        · exact r3cut14 x cost extraLayer a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 z.base3 a1 a2 z.base5 z.base9
        · exact r3cut15 x cost extraLayer a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 z.base3 a1 a2 z.base5 z.base9
        · exact r3cut16 x cost extraLayer a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 z.base3 a1 a2 z.base5 z.base9
        · exact r3cut17 x cost extraLayer a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 z.base3 a1 a2 z.base5 z.base9
      · rcases price with a3|a3|a3|a3|a3|a3
        · exact r3cut0 x a107 a3 z.base2 z.base4 z.base5 z.base6 z.base7
        · exact r3cut1 x a107 a3 z.base2 z.base4 z.base5 z.base6 z.base7
        · exact r3cut18 x cost extraLayer a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base16 z.base2 a0 z.base3 a1 a2 z.base5 z.base9
        · exact r3cut19 x cost extraLayer a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base16 z.base2 a0 z.base3 a1 a2 z.base5 z.base9
        · exact r3cut20 x cost extraLayer a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base16 z.base2 a0 z.base3 a1 a2 z.base5 z.base9
        · exact r3cut21 x cost extraLayer a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base16 z.base2 a0 z.base3 a1 a2 z.base5 z.base9

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.PXLJointLocatorRowsStrong
