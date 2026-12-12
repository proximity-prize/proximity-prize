import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaTerminalPhysical
import ProximityPrize.SubmissionBinaryLower.BetaKernelTerminalTransportLossRows
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.transportLossCutsJoint6412
def Aux102 (x : ℕ→ℚ) : Prop := 3*x 1+4*x 3≤1048575
def Aux105 (x : ℕ→ℚ) : Prop := 5514427-x 2≤4*x 4+2*x 5-2*x 6
def Aux107 (x : ℕ→ℚ) : Prop := 5420101≤x 2
def Aux109 (x : ℕ→ℚ) : Prop := x 2≤5528231
def Cost0 (x : ℕ→ℚ) : Prop := 48*(524288+(x 18-x 19)/2-x 14) ≤ 16*x 10+51*(x 17+x 19)+44*(x 15-2*x 19)+10*(1048576+x 13-x 11-x 10)+(-86)*x 6+40*x 5+60*x 4
def Cost1 (x : ℕ→ℚ) : Prop := 48*(524288+(x 18-x 19)/2-x 14) ≤ 16*x 10+51*(x 17+x 19)+34*(x 15-2*x 19)+10*(1048576+x 13-x 11-x 10)+(-76)*x 6+50*x 5+70*x 4
def Four (x : ℕ→ℚ) : Prop := 48*(524288+(x 18-x 19)/2-x 14) ≤ 22*x 10-(x 17+x 19)+11*(x 15-2*x 19)+20*(1048576+x 13-x 11-x 10)+32*x 17+16*x 15-2*x 6+12*x 5+12*x 4
private theorem r3cut0 (x : ℕ→ℚ) (h0 : Four x) (h1 : flatWronskianJoint6412.Predicate13 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate13 x) (h4 : terminalSmall.Predicate14 x) (h5 : terminalSmall.Predicate15 x) (h6 : terminalSmall.Predicate16 x) (h7 : terminalSmall.Predicate17 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate20 x) (h10 : terminalSmall.Predicate32 x) (h11 : terminalSmall.Predicate34 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate6 x) (h14 : terminalSmall.Predicate7 x) (h15 : terminalSmall.Predicate9 x) : False := by
  unfold Four at h0
  unfold flatWronskianJoint6412.Predicate13 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate13 at h3
  unfold terminalSmall.Predicate14 at h4
  unfold terminalSmall.Predicate15 at h5
  unfold terminalSmall.Predicate16 at h6
  unfold terminalSmall.Predicate17 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate20 at h9
  unfold terminalSmall.Predicate32 at h10
  unfold terminalSmall.Predicate34 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate6 at h13
  unfold terminalSmall.Predicate7 at h14
  unfold terminalSmall.Predicate9 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut1 (x : ℕ→ℚ) (h0 : Four x) (h1 : flatWronskianJoint6412.Predicate18 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate13 x) (h4 : terminalSmall.Predicate14 x) (h5 : terminalSmall.Predicate15 x) (h6 : terminalSmall.Predicate16 x) (h7 : terminalSmall.Predicate17 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate20 x) (h10 : terminalSmall.Predicate32 x) (h11 : terminalSmall.Predicate34 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate6 x) (h15 : terminalSmall.Predicate7 x) (h16 : terminalSmall.Predicate9 x) : False := by
  unfold Four at h0
  unfold flatWronskianJoint6412.Predicate18 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate13 at h3
  unfold terminalSmall.Predicate14 at h4
  unfold terminalSmall.Predicate15 at h5
  unfold terminalSmall.Predicate16 at h6
  unfold terminalSmall.Predicate17 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate20 at h9
  unfold terminalSmall.Predicate32 at h10
  unfold terminalSmall.Predicate34 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate6 at h14
  unfold terminalSmall.Predicate7 at h15
  unfold terminalSmall.Predicate9 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut2 (x : ℕ→ℚ) (h0 : Cost0 x) (h1 : Cost1 x) (h2 : Four x) (h3 : flatWronskianJoint6412.Predicate19 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate1 x) (h6 : terminalSmall.Predicate10 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate15 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate17 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate32 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) : False := by
  unfold Cost0 at h0
  unfold Cost1 at h1
  unfold Four at h2
  unfold flatWronskianJoint6412.Predicate19 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate1 at h5
  unfold terminalSmall.Predicate10 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate15 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate17 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate32 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem r3cut3 (x : ℕ→ℚ) (h0 : Cost0 x) (h1 : Cost1 x) (h2 : Four x) (h3 : flatWronskianJoint6412.Predicate20 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate1 x) (h6 : terminalSmall.Predicate10 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate15 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate17 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate32 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) : False := by
  unfold Cost0 at h0
  unfold Cost1 at h1
  unfold Four at h2
  unfold flatWronskianJoint6412.Predicate20 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate1 at h5
  unfold terminalSmall.Predicate10 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate15 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate17 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate32 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem r3cut4 (x : ℕ→ℚ) (h0 : Cost0 x) (h1 : Cost1 x) (h2 : Four x) (h3 : flatWronskianJoint6412.Predicate21 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate1 x) (h6 : terminalSmall.Predicate10 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate15 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate17 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate32 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) : False := by
  unfold Cost0 at h0
  unfold Cost1 at h1
  unfold Four at h2
  unfold flatWronskianJoint6412.Predicate21 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate1 at h5
  unfold terminalSmall.Predicate10 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate15 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate17 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate32 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem r3cut5 (x : ℕ→ℚ) (h0 : Cost0 x) (h1 : Cost1 x) (h2 : Four x) (h3 : flatWronskianJoint6412.Predicate22 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate1 x) (h6 : terminalSmall.Predicate10 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate15 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate17 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate32 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) : False := by
  unfold Cost0 at h0
  unfold Cost1 at h1
  unfold Four at h2
  unfold flatWronskianJoint6412.Predicate22 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate1 at h5
  unfold terminalSmall.Predicate10 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate15 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate17 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate32 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem r3cut6 (x : ℕ→ℚ) (h0 : Cost0 x) (h1 : Four x) (h2 : flatWronskianJoint6412.Predicate13 x) (h3 : terminalSmall.Predicate1 x) (h4 : terminalSmall.Predicate10 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate15 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate17 x) (h9 : terminalSmall.Predicate2 x) (h10 : terminalSmall.Predicate32 x) (h11 : terminalSmall.Predicate4 x) (h12 : terminalSmall.Predicate6 x) (h13 : terminalSmall.Predicate7 x) (h14 : terminalSmall.Predicate9 x) : False := by
  unfold Cost0 at h0
  unfold Four at h1
  unfold flatWronskianJoint6412.Predicate13 at h2
  unfold terminalSmall.Predicate1 at h3
  unfold terminalSmall.Predicate10 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate17 at h8
  unfold terminalSmall.Predicate2 at h9
  unfold terminalSmall.Predicate32 at h10
  unfold terminalSmall.Predicate4 at h11
  unfold terminalSmall.Predicate6 at h12
  unfold terminalSmall.Predicate7 at h13
  unfold terminalSmall.Predicate9 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem r3cut7 (x : ℕ→ℚ) (h0 : Cost0 x) (h1 : Four x) (h2 : flatWronskianJoint6412.Predicate18 x) (h3 : terminalSmall.Predicate1 x) (h4 : terminalSmall.Predicate10 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate15 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate17 x) (h9 : terminalSmall.Predicate2 x) (h10 : terminalSmall.Predicate32 x) (h11 : terminalSmall.Predicate4 x) (h12 : terminalSmall.Predicate5 x) (h13 : terminalSmall.Predicate6 x) (h14 : terminalSmall.Predicate7 x) (h15 : terminalSmall.Predicate9 x) : False := by
  unfold Cost0 at h0
  unfold Four at h1
  unfold flatWronskianJoint6412.Predicate18 at h2
  unfold terminalSmall.Predicate1 at h3
  unfold terminalSmall.Predicate10 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate17 at h8
  unfold terminalSmall.Predicate2 at h9
  unfold terminalSmall.Predicate32 at h10
  unfold terminalSmall.Predicate4 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate6 at h13
  unfold terminalSmall.Predicate7 at h14
  unfold terminalSmall.Predicate9 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut8 (x : ℕ→ℚ) (h0 : Four x) (h1 : flatWronskianJoint6412.Predicate13 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate2 x) (h10 : terminalSmall.Predicate20 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate34 x) (h13 : terminalSmall.Predicate4 x) (h14 : terminalSmall.Predicate6 x) (h15 : terminalSmall.Predicate7 x) (h16 : terminalSmall.Predicate9 x) : False := by
  unfold Four at h0
  unfold flatWronskianJoint6412.Predicate13 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate2 at h9
  unfold terminalSmall.Predicate20 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate34 at h12
  unfold terminalSmall.Predicate4 at h13
  unfold terminalSmall.Predicate6 at h14
  unfold terminalSmall.Predicate7 at h15
  unfold terminalSmall.Predicate9 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut9 (x : ℕ→ℚ) (h0 : Four x) (h1 : flatWronskianJoint6412.Predicate18 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate2 x) (h10 : terminalSmall.Predicate20 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate34 x) (h13 : terminalSmall.Predicate4 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate6 x) (h16 : terminalSmall.Predicate7 x) (h17 : terminalSmall.Predicate9 x) : False := by
  unfold Four at h0
  unfold flatWronskianJoint6412.Predicate18 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate2 at h9
  unfold terminalSmall.Predicate20 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate34 at h12
  unfold terminalSmall.Predicate4 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate6 at h15
  unfold terminalSmall.Predicate7 at h16
  unfold terminalSmall.Predicate9 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut10 (x : ℕ→ℚ) (h0 : Cost0 x) (h1 : Cost1 x) (h2 : Four x) (h3 : flatWronskianJoint6412.Predicate19 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate1 x) (h6 : terminalSmall.Predicate10 x) (h7 : terminalSmall.Predicate11 x) (h8 : terminalSmall.Predicate13 x) (h9 : terminalSmall.Predicate14 x) (h10 : terminalSmall.Predicate15 x) (h11 : terminalSmall.Predicate16 x) (h12 : terminalSmall.Predicate20 x) (h13 : terminalSmall.Predicate3 x) (h14 : terminalSmall.Predicate33 x) (h15 : terminalSmall.Predicate34 x) (h16 : terminalSmall.Predicate5 x) (h17 : terminalSmall.Predicate9 x) : False := by
  unfold Cost0 at h0
  unfold Cost1 at h1
  unfold Four at h2
  unfold flatWronskianJoint6412.Predicate19 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate1 at h5
  unfold terminalSmall.Predicate10 at h6
  unfold terminalSmall.Predicate11 at h7
  unfold terminalSmall.Predicate13 at h8
  unfold terminalSmall.Predicate14 at h9
  unfold terminalSmall.Predicate15 at h10
  unfold terminalSmall.Predicate16 at h11
  unfold terminalSmall.Predicate20 at h12
  unfold terminalSmall.Predicate3 at h13
  unfold terminalSmall.Predicate33 at h14
  unfold terminalSmall.Predicate34 at h15
  unfold terminalSmall.Predicate5 at h16
  unfold terminalSmall.Predicate9 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut11 (x : ℕ→ℚ) (h0 : Cost0 x) (h1 : Cost1 x) (h2 : Four x) (h3 : flatWronskianJoint6412.Predicate20 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate1 x) (h6 : terminalSmall.Predicate10 x) (h7 : terminalSmall.Predicate11 x) (h8 : terminalSmall.Predicate13 x) (h9 : terminalSmall.Predicate14 x) (h10 : terminalSmall.Predicate15 x) (h11 : terminalSmall.Predicate16 x) (h12 : terminalSmall.Predicate20 x) (h13 : terminalSmall.Predicate3 x) (h14 : terminalSmall.Predicate33 x) (h15 : terminalSmall.Predicate34 x) (h16 : terminalSmall.Predicate5 x) (h17 : terminalSmall.Predicate9 x) : False := by
  unfold Cost0 at h0
  unfold Cost1 at h1
  unfold Four at h2
  unfold flatWronskianJoint6412.Predicate20 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate1 at h5
  unfold terminalSmall.Predicate10 at h6
  unfold terminalSmall.Predicate11 at h7
  unfold terminalSmall.Predicate13 at h8
  unfold terminalSmall.Predicate14 at h9
  unfold terminalSmall.Predicate15 at h10
  unfold terminalSmall.Predicate16 at h11
  unfold terminalSmall.Predicate20 at h12
  unfold terminalSmall.Predicate3 at h13
  unfold terminalSmall.Predicate33 at h14
  unfold terminalSmall.Predicate34 at h15
  unfold terminalSmall.Predicate5 at h16
  unfold terminalSmall.Predicate9 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut12 (x : ℕ→ℚ) (h0 : Cost0 x) (h1 : Cost1 x) (h2 : Four x) (h3 : flatWronskianJoint6412.Predicate21 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate1 x) (h6 : terminalSmall.Predicate10 x) (h7 : terminalSmall.Predicate11 x) (h8 : terminalSmall.Predicate13 x) (h9 : terminalSmall.Predicate14 x) (h10 : terminalSmall.Predicate15 x) (h11 : terminalSmall.Predicate16 x) (h12 : terminalSmall.Predicate20 x) (h13 : terminalSmall.Predicate3 x) (h14 : terminalSmall.Predicate33 x) (h15 : terminalSmall.Predicate34 x) (h16 : terminalSmall.Predicate5 x) (h17 : terminalSmall.Predicate9 x) : False := by
  unfold Cost0 at h0
  unfold Cost1 at h1
  unfold Four at h2
  unfold flatWronskianJoint6412.Predicate21 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate1 at h5
  unfold terminalSmall.Predicate10 at h6
  unfold terminalSmall.Predicate11 at h7
  unfold terminalSmall.Predicate13 at h8
  unfold terminalSmall.Predicate14 at h9
  unfold terminalSmall.Predicate15 at h10
  unfold terminalSmall.Predicate16 at h11
  unfold terminalSmall.Predicate20 at h12
  unfold terminalSmall.Predicate3 at h13
  unfold terminalSmall.Predicate33 at h14
  unfold terminalSmall.Predicate34 at h15
  unfold terminalSmall.Predicate5 at h16
  unfold terminalSmall.Predicate9 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut13 (x : ℕ→ℚ) (h0 : Cost0 x) (h1 : Cost1 x) (h2 : Four x) (h3 : flatWronskianJoint6412.Predicate22 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate1 x) (h6 : terminalSmall.Predicate10 x) (h7 : terminalSmall.Predicate11 x) (h8 : terminalSmall.Predicate13 x) (h9 : terminalSmall.Predicate14 x) (h10 : terminalSmall.Predicate15 x) (h11 : terminalSmall.Predicate16 x) (h12 : terminalSmall.Predicate20 x) (h13 : terminalSmall.Predicate3 x) (h14 : terminalSmall.Predicate33 x) (h15 : terminalSmall.Predicate34 x) (h16 : terminalSmall.Predicate5 x) (h17 : terminalSmall.Predicate9 x) : False := by
  unfold Cost0 at h0
  unfold Cost1 at h1
  unfold Four at h2
  unfold flatWronskianJoint6412.Predicate22 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate1 at h5
  unfold terminalSmall.Predicate10 at h6
  unfold terminalSmall.Predicate11 at h7
  unfold terminalSmall.Predicate13 at h8
  unfold terminalSmall.Predicate14 at h9
  unfold terminalSmall.Predicate15 at h10
  unfold terminalSmall.Predicate16 at h11
  unfold terminalSmall.Predicate20 at h12
  unfold terminalSmall.Predicate3 at h13
  unfold terminalSmall.Predicate33 at h14
  unfold terminalSmall.Predicate34 at h15
  unfold terminalSmall.Predicate5 at h16
  unfold terminalSmall.Predicate9 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut14 (x : ℕ→ℚ) (h0 : Four x) (h1 : flatWronskianJoint6412.Predicate13 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate2 x) (h10 : terminalSmall.Predicate20 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate35 x) (h13 : terminalSmall.Predicate4 x) (h14 : terminalSmall.Predicate6 x) (h15 : terminalSmall.Predicate7 x) (h16 : terminalSmall.Predicate9 x) : False := by
  unfold Four at h0
  unfold flatWronskianJoint6412.Predicate13 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate2 at h9
  unfold terminalSmall.Predicate20 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate35 at h12
  unfold terminalSmall.Predicate4 at h13
  unfold terminalSmall.Predicate6 at h14
  unfold terminalSmall.Predicate7 at h15
  unfold terminalSmall.Predicate9 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut15 (x : ℕ→ℚ) (h0 : Four x) (h1 : flatWronskianJoint6412.Predicate18 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate2 x) (h10 : terminalSmall.Predicate20 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate35 x) (h13 : terminalSmall.Predicate4 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate6 x) (h16 : terminalSmall.Predicate7 x) (h17 : terminalSmall.Predicate9 x) : False := by
  unfold Four at h0
  unfold flatWronskianJoint6412.Predicate18 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate2 at h9
  unfold terminalSmall.Predicate20 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate35 at h12
  unfold terminalSmall.Predicate4 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate6 at h15
  unfold terminalSmall.Predicate7 at h16
  unfold terminalSmall.Predicate9 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut16 (x : ℕ→ℚ) (h0 : Cost0 x) (h1 : Cost1 x) (h2 : Four x) (h3 : flatWronskianJoint6412.Predicate19 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate1 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate12 x) (h8 : terminalSmall.Predicate13 x) (h9 : terminalSmall.Predicate14 x) (h10 : terminalSmall.Predicate16 x) (h11 : terminalSmall.Predicate20 x) (h12 : terminalSmall.Predicate3 x) (h13 : terminalSmall.Predicate33 x) (h14 : terminalSmall.Predicate35 x) (h15 : terminalSmall.Predicate5 x) (h16 : terminalSmall.Predicate9 x) : False := by
  unfold Cost0 at h0
  unfold Cost1 at h1
  unfold Four at h2
  unfold flatWronskianJoint6412.Predicate19 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate1 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate12 at h7
  unfold terminalSmall.Predicate13 at h8
  unfold terminalSmall.Predicate14 at h9
  unfold terminalSmall.Predicate16 at h10
  unfold terminalSmall.Predicate20 at h11
  unfold terminalSmall.Predicate3 at h12
  unfold terminalSmall.Predicate33 at h13
  unfold terminalSmall.Predicate35 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate9 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut17 (x : ℕ→ℚ) (h0 : Cost0 x) (h1 : Cost1 x) (h2 : Four x) (h3 : flatWronskianJoint6412.Predicate20 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate1 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate12 x) (h8 : terminalSmall.Predicate13 x) (h9 : terminalSmall.Predicate14 x) (h10 : terminalSmall.Predicate16 x) (h11 : terminalSmall.Predicate20 x) (h12 : terminalSmall.Predicate3 x) (h13 : terminalSmall.Predicate33 x) (h14 : terminalSmall.Predicate35 x) (h15 : terminalSmall.Predicate5 x) (h16 : terminalSmall.Predicate9 x) : False := by
  unfold Cost0 at h0
  unfold Cost1 at h1
  unfold Four at h2
  unfold flatWronskianJoint6412.Predicate20 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate1 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate12 at h7
  unfold terminalSmall.Predicate13 at h8
  unfold terminalSmall.Predicate14 at h9
  unfold terminalSmall.Predicate16 at h10
  unfold terminalSmall.Predicate20 at h11
  unfold terminalSmall.Predicate3 at h12
  unfold terminalSmall.Predicate33 at h13
  unfold terminalSmall.Predicate35 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate9 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut18 (x : ℕ→ℚ) (h0 : Cost0 x) (h1 : Cost1 x) (h2 : Four x) (h3 : flatWronskianJoint6412.Predicate21 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate1 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate12 x) (h8 : terminalSmall.Predicate13 x) (h9 : terminalSmall.Predicate14 x) (h10 : terminalSmall.Predicate16 x) (h11 : terminalSmall.Predicate20 x) (h12 : terminalSmall.Predicate3 x) (h13 : terminalSmall.Predicate33 x) (h14 : terminalSmall.Predicate35 x) (h15 : terminalSmall.Predicate5 x) (h16 : terminalSmall.Predicate9 x) : False := by
  unfold Cost0 at h0
  unfold Cost1 at h1
  unfold Four at h2
  unfold flatWronskianJoint6412.Predicate21 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate1 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate12 at h7
  unfold terminalSmall.Predicate13 at h8
  unfold terminalSmall.Predicate14 at h9
  unfold terminalSmall.Predicate16 at h10
  unfold terminalSmall.Predicate20 at h11
  unfold terminalSmall.Predicate3 at h12
  unfold terminalSmall.Predicate33 at h13
  unfold terminalSmall.Predicate35 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate9 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut19 (x : ℕ→ℚ) (h0 : Cost0 x) (h1 : Cost1 x) (h2 : Four x) (h3 : flatWronskianJoint6412.Predicate22 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate1 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate12 x) (h8 : terminalSmall.Predicate13 x) (h9 : terminalSmall.Predicate14 x) (h10 : terminalSmall.Predicate16 x) (h11 : terminalSmall.Predicate20 x) (h12 : terminalSmall.Predicate3 x) (h13 : terminalSmall.Predicate33 x) (h14 : terminalSmall.Predicate35 x) (h15 : terminalSmall.Predicate5 x) (h16 : terminalSmall.Predicate9 x) : False := by
  unfold Cost0 at h0
  unfold Cost1 at h1
  unfold Four at h2
  unfold flatWronskianJoint6412.Predicate22 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate1 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate12 at h7
  unfold terminalSmall.Predicate13 at h8
  unfold terminalSmall.Predicate14 at h9
  unfold terminalSmall.Predicate16 at h10
  unfold terminalSmall.Predicate20 at h11
  unfold terminalSmall.Predicate3 at h12
  unfold terminalSmall.Predicate33 at h13
  unfold terminalSmall.Predicate35 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate9 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut20 (x : ℕ→ℚ) (h0 : Four x) (h1 : flatWronskianJoint6412.Predicate13 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate2 x) (h10 : terminalSmall.Predicate24 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate34 x) (h13 : terminalSmall.Predicate4 x) (h14 : terminalSmall.Predicate6 x) (h15 : terminalSmall.Predicate7 x) (h16 : terminalSmall.Predicate9 x) : False := by
  unfold Four at h0
  unfold flatWronskianJoint6412.Predicate13 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate2 at h9
  unfold terminalSmall.Predicate24 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate34 at h12
  unfold terminalSmall.Predicate4 at h13
  unfold terminalSmall.Predicate6 at h14
  unfold terminalSmall.Predicate7 at h15
  unfold terminalSmall.Predicate9 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut21 (x : ℕ→ℚ) (h0 : Cost0 x) (h1 : Four x) (h2 : flatWronskianJoint6412.Predicate18 x) (h3 : terminalSmall.Predicate1 x) (h4 : terminalSmall.Predicate10 x) (h5 : terminalSmall.Predicate11 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate14 x) (h8 : terminalSmall.Predicate15 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate2 x) (h11 : terminalSmall.Predicate24 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate34 x) (h14 : terminalSmall.Predicate4 x) (h15 : terminalSmall.Predicate5 x) (h16 : terminalSmall.Predicate6 x) (h17 : terminalSmall.Predicate7 x) (h18 : terminalSmall.Predicate9 x) : False := by
  unfold Cost0 at h0
  unfold Four at h1
  unfold flatWronskianJoint6412.Predicate18 at h2
  unfold terminalSmall.Predicate1 at h3
  unfold terminalSmall.Predicate10 at h4
  unfold terminalSmall.Predicate11 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate14 at h7
  unfold terminalSmall.Predicate15 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate2 at h10
  unfold terminalSmall.Predicate24 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate34 at h13
  unfold terminalSmall.Predicate4 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate6 at h16
  unfold terminalSmall.Predicate7 at h17
  unfold terminalSmall.Predicate9 at h18
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private theorem r3cut22 (x : ℕ→ℚ) (h0 : Cost0 x) (h1 : Cost1 x) (h2 : Four x) (h3 : flatWronskianJoint6412.Predicate19 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate1 x) (h6 : terminalSmall.Predicate10 x) (h7 : terminalSmall.Predicate11 x) (h8 : terminalSmall.Predicate13 x) (h9 : terminalSmall.Predicate14 x) (h10 : terminalSmall.Predicate15 x) (h11 : terminalSmall.Predicate16 x) (h12 : terminalSmall.Predicate24 x) (h13 : terminalSmall.Predicate3 x) (h14 : terminalSmall.Predicate33 x) (h15 : terminalSmall.Predicate34 x) (h16 : terminalSmall.Predicate5 x) (h17 : terminalSmall.Predicate9 x) : False := by
  unfold Cost0 at h0
  unfold Cost1 at h1
  unfold Four at h2
  unfold flatWronskianJoint6412.Predicate19 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate1 at h5
  unfold terminalSmall.Predicate10 at h6
  unfold terminalSmall.Predicate11 at h7
  unfold terminalSmall.Predicate13 at h8
  unfold terminalSmall.Predicate14 at h9
  unfold terminalSmall.Predicate15 at h10
  unfold terminalSmall.Predicate16 at h11
  unfold terminalSmall.Predicate24 at h12
  unfold terminalSmall.Predicate3 at h13
  unfold terminalSmall.Predicate33 at h14
  unfold terminalSmall.Predicate34 at h15
  unfold terminalSmall.Predicate5 at h16
  unfold terminalSmall.Predicate9 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut23 (x : ℕ→ℚ) (h0 : Cost0 x) (h1 : Cost1 x) (h2 : Four x) (h3 : flatWronskianJoint6412.Predicate20 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate1 x) (h6 : terminalSmall.Predicate10 x) (h7 : terminalSmall.Predicate11 x) (h8 : terminalSmall.Predicate13 x) (h9 : terminalSmall.Predicate14 x) (h10 : terminalSmall.Predicate15 x) (h11 : terminalSmall.Predicate16 x) (h12 : terminalSmall.Predicate24 x) (h13 : terminalSmall.Predicate3 x) (h14 : terminalSmall.Predicate33 x) (h15 : terminalSmall.Predicate34 x) (h16 : terminalSmall.Predicate5 x) (h17 : terminalSmall.Predicate9 x) : False := by
  unfold Cost0 at h0
  unfold Cost1 at h1
  unfold Four at h2
  unfold flatWronskianJoint6412.Predicate20 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate1 at h5
  unfold terminalSmall.Predicate10 at h6
  unfold terminalSmall.Predicate11 at h7
  unfold terminalSmall.Predicate13 at h8
  unfold terminalSmall.Predicate14 at h9
  unfold terminalSmall.Predicate15 at h10
  unfold terminalSmall.Predicate16 at h11
  unfold terminalSmall.Predicate24 at h12
  unfold terminalSmall.Predicate3 at h13
  unfold terminalSmall.Predicate33 at h14
  unfold terminalSmall.Predicate34 at h15
  unfold terminalSmall.Predicate5 at h16
  unfold terminalSmall.Predicate9 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut24 (x : ℕ→ℚ) (h0 : Cost0 x) (h1 : Cost1 x) (h2 : Four x) (h3 : flatWronskianJoint6412.Predicate21 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate1 x) (h6 : terminalSmall.Predicate10 x) (h7 : terminalSmall.Predicate11 x) (h8 : terminalSmall.Predicate13 x) (h9 : terminalSmall.Predicate14 x) (h10 : terminalSmall.Predicate15 x) (h11 : terminalSmall.Predicate16 x) (h12 : terminalSmall.Predicate24 x) (h13 : terminalSmall.Predicate3 x) (h14 : terminalSmall.Predicate33 x) (h15 : terminalSmall.Predicate34 x) (h16 : terminalSmall.Predicate5 x) (h17 : terminalSmall.Predicate9 x) : False := by
  unfold Cost0 at h0
  unfold Cost1 at h1
  unfold Four at h2
  unfold flatWronskianJoint6412.Predicate21 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate1 at h5
  unfold terminalSmall.Predicate10 at h6
  unfold terminalSmall.Predicate11 at h7
  unfold terminalSmall.Predicate13 at h8
  unfold terminalSmall.Predicate14 at h9
  unfold terminalSmall.Predicate15 at h10
  unfold terminalSmall.Predicate16 at h11
  unfold terminalSmall.Predicate24 at h12
  unfold terminalSmall.Predicate3 at h13
  unfold terminalSmall.Predicate33 at h14
  unfold terminalSmall.Predicate34 at h15
  unfold terminalSmall.Predicate5 at h16
  unfold terminalSmall.Predicate9 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut25 (x : ℕ→ℚ) (h0 : Cost0 x) (h1 : Cost1 x) (h2 : Four x) (h3 : flatWronskianJoint6412.Predicate22 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate1 x) (h6 : terminalSmall.Predicate10 x) (h7 : terminalSmall.Predicate11 x) (h8 : terminalSmall.Predicate13 x) (h9 : terminalSmall.Predicate14 x) (h10 : terminalSmall.Predicate15 x) (h11 : terminalSmall.Predicate16 x) (h12 : terminalSmall.Predicate24 x) (h13 : terminalSmall.Predicate3 x) (h14 : terminalSmall.Predicate33 x) (h15 : terminalSmall.Predicate34 x) (h16 : terminalSmall.Predicate5 x) (h17 : terminalSmall.Predicate9 x) : False := by
  unfold Cost0 at h0
  unfold Cost1 at h1
  unfold Four at h2
  unfold flatWronskianJoint6412.Predicate22 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate1 at h5
  unfold terminalSmall.Predicate10 at h6
  unfold terminalSmall.Predicate11 at h7
  unfold terminalSmall.Predicate13 at h8
  unfold terminalSmall.Predicate14 at h9
  unfold terminalSmall.Predicate15 at h10
  unfold terminalSmall.Predicate16 at h11
  unfold terminalSmall.Predicate24 at h12
  unfold terminalSmall.Predicate3 at h13
  unfold terminalSmall.Predicate33 at h14
  unfold terminalSmall.Predicate34 at h15
  unfold terminalSmall.Predicate5 at h16
  unfold terminalSmall.Predicate9 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut26 (x : ℕ→ℚ) (h0 : Cost0 x) (h1 : Four x) (h2 : flatWronskianJoint6412.Predicate13 x) (h3 : terminalSmall.Predicate1 x) (h4 : terminalSmall.Predicate10 x) (h5 : terminalSmall.Predicate11 x) (h6 : terminalSmall.Predicate12 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate14 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate2 x) (h11 : terminalSmall.Predicate24 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate4 x) (h15 : terminalSmall.Predicate6 x) (h16 : terminalSmall.Predicate7 x) (h17 : terminalSmall.Predicate9 x) : False := by
  unfold Cost0 at h0
  unfold Four at h1
  unfold flatWronskianJoint6412.Predicate13 at h2
  unfold terminalSmall.Predicate1 at h3
  unfold terminalSmall.Predicate10 at h4
  unfold terminalSmall.Predicate11 at h5
  unfold terminalSmall.Predicate12 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate2 at h10
  unfold terminalSmall.Predicate24 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate4 at h14
  unfold terminalSmall.Predicate6 at h15
  unfold terminalSmall.Predicate7 at h16
  unfold terminalSmall.Predicate9 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut27 (x : ℕ→ℚ) (h0 : Cost0 x) (h1 : Four x) (h2 : flatWronskianJoint6412.Predicate18 x) (h3 : terminalSmall.Predicate1 x) (h4 : terminalSmall.Predicate10 x) (h5 : terminalSmall.Predicate11 x) (h6 : terminalSmall.Predicate12 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate14 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate2 x) (h11 : terminalSmall.Predicate24 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate4 x) (h15 : terminalSmall.Predicate5 x) (h16 : terminalSmall.Predicate6 x) (h17 : terminalSmall.Predicate7 x) (h18 : terminalSmall.Predicate9 x) : False := by
  unfold Cost0 at h0
  unfold Four at h1
  unfold flatWronskianJoint6412.Predicate18 at h2
  unfold terminalSmall.Predicate1 at h3
  unfold terminalSmall.Predicate10 at h4
  unfold terminalSmall.Predicate11 at h5
  unfold terminalSmall.Predicate12 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate2 at h10
  unfold terminalSmall.Predicate24 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate4 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate6 at h16
  unfold terminalSmall.Predicate7 at h17
  unfold terminalSmall.Predicate9 at h18
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private theorem r3cut28 (x : ℕ→ℚ) (h0 : Cost0 x) (h1 : Cost1 x) (h2 : Four x) (h3 : flatWronskianJoint6412.Predicate19 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate1 x) (h6 : terminalSmall.Predicate10 x) (h7 : terminalSmall.Predicate11 x) (h8 : terminalSmall.Predicate12 x) (h9 : terminalSmall.Predicate13 x) (h10 : terminalSmall.Predicate14 x) (h11 : terminalSmall.Predicate16 x) (h12 : terminalSmall.Predicate24 x) (h13 : terminalSmall.Predicate3 x) (h14 : terminalSmall.Predicate33 x) (h15 : terminalSmall.Predicate35 x) (h16 : terminalSmall.Predicate5 x) (h17 : terminalSmall.Predicate9 x) : False := by
  unfold Cost0 at h0
  unfold Cost1 at h1
  unfold Four at h2
  unfold flatWronskianJoint6412.Predicate19 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate1 at h5
  unfold terminalSmall.Predicate10 at h6
  unfold terminalSmall.Predicate11 at h7
  unfold terminalSmall.Predicate12 at h8
  unfold terminalSmall.Predicate13 at h9
  unfold terminalSmall.Predicate14 at h10
  unfold terminalSmall.Predicate16 at h11
  unfold terminalSmall.Predicate24 at h12
  unfold terminalSmall.Predicate3 at h13
  unfold terminalSmall.Predicate33 at h14
  unfold terminalSmall.Predicate35 at h15
  unfold terminalSmall.Predicate5 at h16
  unfold terminalSmall.Predicate9 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut29 (x : ℕ→ℚ) (h0 : Cost0 x) (h1 : Cost1 x) (h2 : Four x) (h3 : flatWronskianJoint6412.Predicate20 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate1 x) (h6 : terminalSmall.Predicate10 x) (h7 : terminalSmall.Predicate11 x) (h8 : terminalSmall.Predicate12 x) (h9 : terminalSmall.Predicate13 x) (h10 : terminalSmall.Predicate14 x) (h11 : terminalSmall.Predicate16 x) (h12 : terminalSmall.Predicate24 x) (h13 : terminalSmall.Predicate3 x) (h14 : terminalSmall.Predicate33 x) (h15 : terminalSmall.Predicate35 x) (h16 : terminalSmall.Predicate5 x) (h17 : terminalSmall.Predicate9 x) : False := by
  unfold Cost0 at h0
  unfold Cost1 at h1
  unfold Four at h2
  unfold flatWronskianJoint6412.Predicate20 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate1 at h5
  unfold terminalSmall.Predicate10 at h6
  unfold terminalSmall.Predicate11 at h7
  unfold terminalSmall.Predicate12 at h8
  unfold terminalSmall.Predicate13 at h9
  unfold terminalSmall.Predicate14 at h10
  unfold terminalSmall.Predicate16 at h11
  unfold terminalSmall.Predicate24 at h12
  unfold terminalSmall.Predicate3 at h13
  unfold terminalSmall.Predicate33 at h14
  unfold terminalSmall.Predicate35 at h15
  unfold terminalSmall.Predicate5 at h16
  unfold terminalSmall.Predicate9 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut30 (x : ℕ→ℚ) (h0 : Cost0 x) (h1 : Cost1 x) (h2 : Four x) (h3 : flatWronskianJoint6412.Predicate21 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate1 x) (h6 : terminalSmall.Predicate10 x) (h7 : terminalSmall.Predicate11 x) (h8 : terminalSmall.Predicate12 x) (h9 : terminalSmall.Predicate13 x) (h10 : terminalSmall.Predicate14 x) (h11 : terminalSmall.Predicate16 x) (h12 : terminalSmall.Predicate24 x) (h13 : terminalSmall.Predicate3 x) (h14 : terminalSmall.Predicate33 x) (h15 : terminalSmall.Predicate35 x) (h16 : terminalSmall.Predicate5 x) (h17 : terminalSmall.Predicate9 x) : False := by
  unfold Cost0 at h0
  unfold Cost1 at h1
  unfold Four at h2
  unfold flatWronskianJoint6412.Predicate21 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate1 at h5
  unfold terminalSmall.Predicate10 at h6
  unfold terminalSmall.Predicate11 at h7
  unfold terminalSmall.Predicate12 at h8
  unfold terminalSmall.Predicate13 at h9
  unfold terminalSmall.Predicate14 at h10
  unfold terminalSmall.Predicate16 at h11
  unfold terminalSmall.Predicate24 at h12
  unfold terminalSmall.Predicate3 at h13
  unfold terminalSmall.Predicate33 at h14
  unfold terminalSmall.Predicate35 at h15
  unfold terminalSmall.Predicate5 at h16
  unfold terminalSmall.Predicate9 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut31 (x : ℕ→ℚ) (h0 : Cost0 x) (h1 : Cost1 x) (h2 : Four x) (h3 : flatWronskianJoint6412.Predicate22 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate1 x) (h6 : terminalSmall.Predicate10 x) (h7 : terminalSmall.Predicate11 x) (h8 : terminalSmall.Predicate12 x) (h9 : terminalSmall.Predicate13 x) (h10 : terminalSmall.Predicate14 x) (h11 : terminalSmall.Predicate16 x) (h12 : terminalSmall.Predicate24 x) (h13 : terminalSmall.Predicate3 x) (h14 : terminalSmall.Predicate33 x) (h15 : terminalSmall.Predicate35 x) (h16 : terminalSmall.Predicate5 x) (h17 : terminalSmall.Predicate9 x) : False := by
  unfold Cost0 at h0
  unfold Cost1 at h1
  unfold Four at h2
  unfold flatWronskianJoint6412.Predicate22 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate1 at h5
  unfold terminalSmall.Predicate10 at h6
  unfold terminalSmall.Predicate11 at h7
  unfold terminalSmall.Predicate12 at h8
  unfold terminalSmall.Predicate13 at h9
  unfold terminalSmall.Predicate14 at h10
  unfold terminalSmall.Predicate16 at h11
  unfold terminalSmall.Predicate24 at h12
  unfold terminalSmall.Predicate3 at h13
  unfold terminalSmall.Predicate33 at h14
  unfold terminalSmall.Predicate35 at h15
  unfold terminalSmall.Predicate5 at h16
  unfold terminalSmall.Predicate9 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
theorem exclude (x : ℕ→ℚ) (z : TerminalComparisonRows x)
    (rd : terminalTransportLoss.Predicate17 x) (re : terminalTransportLoss.Predicate26 x)
    (rf : terminalTransportLoss.Predicate28 x) (rg : terminalTransportLoss.Predicate1350 x)
    (rh : terminalTransportLoss.Predicate1351 x) (ri : terminalTransportLoss.Predicate1352 x)
    (a102 : Aux102 x) (a105 : Aux105 x) (a107 : Aux107 x) (a109 : Aux109 x) (price : flatWronskianJoint6412.PriceFailure x)  (extraCost0 : Cost0 x) (extraCost1 : Cost1 x) (extraFour : Four x) : False := by
  rcases z.first with a0|a0
  · rcases z.shifted with a1|a1
    · rcases z.polar with a2|a2
      · rcases price with a3|a3|a3|a3|a3|a3
        · exact r3cut0 x extraFour a3 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a1 a2 z.base4 z.base6 z.base7 z.base9
        · exact r3cut1 x extraFour a3 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a1 a2 z.base4 z.base5 z.base6 z.base7 z.base9
        · exact r3cut2 x extraCost0 extraCost1 extraFour a3 z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 a1 z.base5 z.base9
        · exact r3cut3 x extraCost0 extraCost1 extraFour a3 z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 a1 z.base5 z.base9
        · exact r3cut4 x extraCost0 extraCost1 extraFour a3 z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 a1 z.base5 z.base9
        · exact r3cut5 x extraCost0 extraCost1 extraFour a3 z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 a1 z.base5 z.base9
      · rcases price with a3|a3|a3|a3|a3|a3
        · exact r3cut6 x extraCost0 extraFour a3 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base2 a1 z.base4 z.base6 z.base7 z.base9
        · exact r3cut7 x extraCost0 extraFour a3 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base2 a1 z.base4 z.base5 z.base6 z.base7 z.base9
        · exact r3cut2 x extraCost0 extraCost1 extraFour a3 z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 a1 z.base5 z.base9
        · exact r3cut3 x extraCost0 extraCost1 extraFour a3 z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 a1 z.base5 z.base9
        · exact r3cut4 x extraCost0 extraCost1 extraFour a3 z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 a1 z.base5 z.base9
        · exact r3cut5 x extraCost0 extraCost1 extraFour a3 z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 a1 z.base5 z.base9
    · rcases z.polar with a2|a2
      · rcases price with a3|a3|a3|a3|a3|a3
        · exact r3cut8 x extraFour a3 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a1 a2 z.base4 z.base6 z.base7 z.base9
        · exact r3cut9 x extraFour a3 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a1 a2 z.base4 z.base5 z.base6 z.base7 z.base9
        · exact r3cut10 x extraCost0 extraCost1 extraFour a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a1 a2 z.base5 z.base9
        · exact r3cut11 x extraCost0 extraCost1 extraFour a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a1 a2 z.base5 z.base9
        · exact r3cut12 x extraCost0 extraCost1 extraFour a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a1 a2 z.base5 z.base9
        · exact r3cut13 x extraCost0 extraCost1 extraFour a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a1 a2 z.base5 z.base9
      · rcases price with a3|a3|a3|a3|a3|a3
        · exact r3cut14 x extraFour a3 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a1 a2 z.base4 z.base6 z.base7 z.base9
        · exact r3cut15 x extraFour a3 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a1 a2 z.base4 z.base5 z.base6 z.base7 z.base9
        · exact r3cut16 x extraCost0 extraCost1 extraFour a3 z.base0 z.base1 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a1 a2 z.base5 z.base9
        · exact r3cut17 x extraCost0 extraCost1 extraFour a3 z.base0 z.base1 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a1 a2 z.base5 z.base9
        · exact r3cut18 x extraCost0 extraCost1 extraFour a3 z.base0 z.base1 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a1 a2 z.base5 z.base9
        · exact r3cut19 x extraCost0 extraCost1 extraFour a3 z.base0 z.base1 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a1 a2 z.base5 z.base9
  · rcases z.shifted with a1|a1
    · rcases z.polar with a2|a2
      · rcases price with a3|a3|a3|a3|a3|a3
        · exact r3cut6 x extraCost0 extraFour a3 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base2 a1 z.base4 z.base6 z.base7 z.base9
        · exact r3cut7 x extraCost0 extraFour a3 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base2 a1 z.base4 z.base5 z.base6 z.base7 z.base9
        · exact r3cut2 x extraCost0 extraCost1 extraFour a3 z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 a1 z.base5 z.base9
        · exact r3cut3 x extraCost0 extraCost1 extraFour a3 z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 a1 z.base5 z.base9
        · exact r3cut4 x extraCost0 extraCost1 extraFour a3 z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 a1 z.base5 z.base9
        · exact r3cut5 x extraCost0 extraCost1 extraFour a3 z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 a1 z.base5 z.base9
      · rcases price with a3|a3|a3|a3|a3|a3
        · exact r3cut6 x extraCost0 extraFour a3 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base2 a1 z.base4 z.base6 z.base7 z.base9
        · exact r3cut7 x extraCost0 extraFour a3 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base2 a1 z.base4 z.base5 z.base6 z.base7 z.base9
        · exact r3cut2 x extraCost0 extraCost1 extraFour a3 z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 a1 z.base5 z.base9
        · exact r3cut3 x extraCost0 extraCost1 extraFour a3 z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 a1 z.base5 z.base9
        · exact r3cut4 x extraCost0 extraCost1 extraFour a3 z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 a1 z.base5 z.base9
        · exact r3cut5 x extraCost0 extraCost1 extraFour a3 z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 a1 z.base5 z.base9
    · rcases z.polar with a2|a2
      · rcases price with a3|a3|a3|a3|a3|a3
        · exact r3cut20 x extraFour a3 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a1 a2 z.base4 z.base6 z.base7 z.base9
        · exact r3cut21 x extraCost0 extraFour a3 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a1 a2 z.base4 z.base5 z.base6 z.base7 z.base9
        · exact r3cut22 x extraCost0 extraCost1 extraFour a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a1 a2 z.base5 z.base9
        · exact r3cut23 x extraCost0 extraCost1 extraFour a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a1 a2 z.base5 z.base9
        · exact r3cut24 x extraCost0 extraCost1 extraFour a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a1 a2 z.base5 z.base9
        · exact r3cut25 x extraCost0 extraCost1 extraFour a3 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a1 a2 z.base5 z.base9
      · rcases price with a3|a3|a3|a3|a3|a3
        · exact r3cut26 x extraCost0 extraFour a3 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 z.base2 a0 a1 a2 z.base4 z.base6 z.base7 z.base9
        · exact r3cut27 x extraCost0 extraFour a3 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 z.base2 a0 a1 a2 z.base4 z.base5 z.base6 z.base7 z.base9
        · exact r3cut28 x extraCost0 extraCost1 extraFour a3 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a1 a2 z.base5 z.base9
        · exact r3cut29 x extraCost0 extraCost1 extraFour a3 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a1 a2 z.base5 z.base9
        · exact r3cut30 x extraCost0 extraCost1 extraFour a3 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a1 a2 z.base5 z.base9
        · exact r3cut31 x extraCost0 extraCost1 extraFour a3 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a1 a2 z.base5 z.base9

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.transportLossCutsJoint6412
