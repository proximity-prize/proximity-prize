import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaTerminalPhysical
import ProximityPrize.SubmissionBinaryLower.BetaKernelTerminalTransportLossRows
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.PXLJointTwelve6416
def Aux102 (x : ℕ→ℚ) : Prop := 3*x 1+4*x 3≤1048575
def Aux105 (x : ℕ→ℚ) : Prop := 5514427-x 2≤4*x 4+2*x 5-2*x 6
def Aux107 (x : ℕ→ℚ) : Prop := 5420101≤x 2
def Aux109 (x : ℕ→ℚ) : Prop := x 2≤5528231
def SiteTwelve (x : ℕ→ℚ) : Prop := 48*(524288+(x 18-x 19)/2-x 14) ≤ 22*x 10+33*(x 17+x 19)+10*(x 15-2*x 19)+18*(1048576+x 13-x 11-x 10)+20*x 5+20*x 4
def YFixed (x : ℕ→ℚ) : Prop := x 15-2*x 19=8192
def CostZero1 (x : ℕ→ℚ) : Prop := 48*(524288+(x 18-x 19)/2-x 14) ≤ 16*x 10+51*(x 17+x 19)+32*(x 15-2*x 19)+10*(1048576+x 13-x 11-x 10)+(-76)*x 6+50*x 5+70*x 4
private theorem r3cut0 (x : ℕ→ℚ) (h0 : SiteTwelve x) (h1 : YFixed x) (h2 : flatWronskianJoint6412.Predicate13 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate15 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate32 x) (h10 : terminalSmall.Predicate4 x) (h11 : terminalSmall.Predicate6 x) (h12 : terminalSmall.Predicate7 x) (h13 : terminalSmall.Predicate8 x) (h14 : terminalSmall.Predicate9 x) : False := by
  unfold SiteTwelve at h0
  unfold YFixed at h1
  unfold flatWronskianJoint6412.Predicate13 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate32 at h9
  unfold terminalSmall.Predicate4 at h10
  unfold terminalSmall.Predicate6 at h11
  unfold terminalSmall.Predicate7 at h12
  unfold terminalSmall.Predicate8 at h13
  unfold terminalSmall.Predicate9 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem r3cut1 (x : ℕ→ℚ) (h0 : SiteTwelve x) (h1 : YFixed x) (h2 : flatWronskianJoint6412.Predicate18 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate15 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate32 x) (h10 : terminalSmall.Predicate4 x) (h11 : terminalSmall.Predicate5 x) (h12 : terminalSmall.Predicate6 x) (h13 : terminalSmall.Predicate7 x) (h14 : terminalSmall.Predicate8 x) (h15 : terminalSmall.Predicate9 x) : False := by
  unfold SiteTwelve at h0
  unfold YFixed at h1
  unfold flatWronskianJoint6412.Predicate18 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate32 at h9
  unfold terminalSmall.Predicate4 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate6 at h12
  unfold terminalSmall.Predicate7 at h13
  unfold terminalSmall.Predicate8 at h14
  unfold terminalSmall.Predicate9 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut2 (x : ℕ→ℚ) (h0 : CostZero1 x) (h1 : SiteTwelve x) (h2 : YFixed x) (h3 : flatWronskianJoint6412.Predicate19 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate1 x) (h6 : terminalSmall.Predicate10 x) (h7 : terminalSmall.Predicate11 x) (h8 : terminalSmall.Predicate13 x) (h9 : terminalSmall.Predicate15 x) (h10 : terminalSmall.Predicate16 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate32 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate8 x) (h15 : terminalSmall.Predicate9 x) : False := by
  unfold CostZero1 at h0
  unfold SiteTwelve at h1
  unfold YFixed at h2
  unfold flatWronskianJoint6412.Predicate19 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate1 at h5
  unfold terminalSmall.Predicate10 at h6
  unfold terminalSmall.Predicate11 at h7
  unfold terminalSmall.Predicate13 at h8
  unfold terminalSmall.Predicate15 at h9
  unfold terminalSmall.Predicate16 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate32 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate8 at h14
  unfold terminalSmall.Predicate9 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut3 (x : ℕ→ℚ) (h0 : CostZero1 x) (h1 : SiteTwelve x) (h2 : YFixed x) (h3 : flatWronskianJoint6412.Predicate20 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate1 x) (h6 : terminalSmall.Predicate10 x) (h7 : terminalSmall.Predicate11 x) (h8 : terminalSmall.Predicate13 x) (h9 : terminalSmall.Predicate15 x) (h10 : terminalSmall.Predicate16 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate32 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate8 x) (h15 : terminalSmall.Predicate9 x) : False := by
  unfold CostZero1 at h0
  unfold SiteTwelve at h1
  unfold YFixed at h2
  unfold flatWronskianJoint6412.Predicate20 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate1 at h5
  unfold terminalSmall.Predicate10 at h6
  unfold terminalSmall.Predicate11 at h7
  unfold terminalSmall.Predicate13 at h8
  unfold terminalSmall.Predicate15 at h9
  unfold terminalSmall.Predicate16 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate32 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate8 at h14
  unfold terminalSmall.Predicate9 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut4 (x : ℕ→ℚ) (h0 : CostZero1 x) (h1 : SiteTwelve x) (h2 : YFixed x) (h3 : flatWronskianJoint6412.Predicate21 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate1 x) (h6 : terminalSmall.Predicate10 x) (h7 : terminalSmall.Predicate11 x) (h8 : terminalSmall.Predicate13 x) (h9 : terminalSmall.Predicate15 x) (h10 : terminalSmall.Predicate16 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate32 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate8 x) (h15 : terminalSmall.Predicate9 x) : False := by
  unfold CostZero1 at h0
  unfold SiteTwelve at h1
  unfold YFixed at h2
  unfold flatWronskianJoint6412.Predicate21 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate1 at h5
  unfold terminalSmall.Predicate10 at h6
  unfold terminalSmall.Predicate11 at h7
  unfold terminalSmall.Predicate13 at h8
  unfold terminalSmall.Predicate15 at h9
  unfold terminalSmall.Predicate16 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate32 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate8 at h14
  unfold terminalSmall.Predicate9 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut5 (x : ℕ→ℚ) (h0 : CostZero1 x) (h1 : SiteTwelve x) (h2 : YFixed x) (h3 : flatWronskianJoint6412.Predicate22 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate1 x) (h6 : terminalSmall.Predicate10 x) (h7 : terminalSmall.Predicate11 x) (h8 : terminalSmall.Predicate13 x) (h9 : terminalSmall.Predicate15 x) (h10 : terminalSmall.Predicate16 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate32 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate8 x) (h15 : terminalSmall.Predicate9 x) : False := by
  unfold CostZero1 at h0
  unfold SiteTwelve at h1
  unfold YFixed at h2
  unfold flatWronskianJoint6412.Predicate22 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate1 at h5
  unfold terminalSmall.Predicate10 at h6
  unfold terminalSmall.Predicate11 at h7
  unfold terminalSmall.Predicate13 at h8
  unfold terminalSmall.Predicate15 at h9
  unfold terminalSmall.Predicate16 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate32 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate8 at h14
  unfold terminalSmall.Predicate9 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut6 (x : ℕ→ℚ) (h0 : SiteTwelve x) (h1 : YFixed x) (h2 : flatWronskianJoint6412.Predicate13 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate12 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate14 x) (h8 : terminalSmall.Predicate15 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate2 x) (h11 : terminalSmall.Predicate20 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate4 x) (h14 : terminalSmall.Predicate6 x) (h15 : terminalSmall.Predicate7 x) (h16 : terminalSmall.Predicate9 x) : False := by
  unfold SiteTwelve at h0
  unfold YFixed at h1
  unfold flatWronskianJoint6412.Predicate13 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate12 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate14 at h7
  unfold terminalSmall.Predicate15 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate2 at h10
  unfold terminalSmall.Predicate20 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate4 at h13
  unfold terminalSmall.Predicate6 at h14
  unfold terminalSmall.Predicate7 at h15
  unfold terminalSmall.Predicate9 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut7 (x : ℕ→ℚ) (h0 : SiteTwelve x) (h1 : YFixed x) (h2 : flatWronskianJoint6412.Predicate18 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate12 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate14 x) (h8 : terminalSmall.Predicate15 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate2 x) (h11 : terminalSmall.Predicate20 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate6 x) (h15 : terminalSmall.Predicate7 x) (h16 : terminalSmall.Predicate8 x) (h17 : terminalSmall.Predicate9 x) : False := by
  unfold SiteTwelve at h0
  unfold YFixed at h1
  unfold flatWronskianJoint6412.Predicate18 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate12 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate14 at h7
  unfold terminalSmall.Predicate15 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate2 at h10
  unfold terminalSmall.Predicate20 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate6 at h14
  unfold terminalSmall.Predicate7 at h15
  unfold terminalSmall.Predicate8 at h16
  unfold terminalSmall.Predicate9 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut8 (x : ℕ→ℚ) (h0 : CostZero1 x) (h1 : SiteTwelve x) (h2 : YFixed x) (h3 : flatWronskianJoint6412.Predicate19 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate1 x) (h6 : terminalSmall.Predicate10 x) (h7 : terminalSmall.Predicate11 x) (h8 : terminalSmall.Predicate12 x) (h9 : terminalSmall.Predicate13 x) (h10 : terminalSmall.Predicate14 x) (h11 : terminalSmall.Predicate15 x) (h12 : terminalSmall.Predicate16 x) (h13 : terminalSmall.Predicate20 x) (h14 : terminalSmall.Predicate3 x) (h15 : terminalSmall.Predicate33 x) (h16 : terminalSmall.Predicate5 x) (h17 : terminalSmall.Predicate9 x) : False := by
  unfold CostZero1 at h0
  unfold SiteTwelve at h1
  unfold YFixed at h2
  unfold flatWronskianJoint6412.Predicate19 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate1 at h5
  unfold terminalSmall.Predicate10 at h6
  unfold terminalSmall.Predicate11 at h7
  unfold terminalSmall.Predicate12 at h8
  unfold terminalSmall.Predicate13 at h9
  unfold terminalSmall.Predicate14 at h10
  unfold terminalSmall.Predicate15 at h11
  unfold terminalSmall.Predicate16 at h12
  unfold terminalSmall.Predicate20 at h13
  unfold terminalSmall.Predicate3 at h14
  unfold terminalSmall.Predicate33 at h15
  unfold terminalSmall.Predicate5 at h16
  unfold terminalSmall.Predicate9 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut9 (x : ℕ→ℚ) (h0 : CostZero1 x) (h1 : SiteTwelve x) (h2 : YFixed x) (h3 : flatWronskianJoint6412.Predicate20 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate1 x) (h6 : terminalSmall.Predicate10 x) (h7 : terminalSmall.Predicate11 x) (h8 : terminalSmall.Predicate12 x) (h9 : terminalSmall.Predicate13 x) (h10 : terminalSmall.Predicate14 x) (h11 : terminalSmall.Predicate15 x) (h12 : terminalSmall.Predicate16 x) (h13 : terminalSmall.Predicate20 x) (h14 : terminalSmall.Predicate3 x) (h15 : terminalSmall.Predicate33 x) (h16 : terminalSmall.Predicate5 x) (h17 : terminalSmall.Predicate9 x) : False := by
  unfold CostZero1 at h0
  unfold SiteTwelve at h1
  unfold YFixed at h2
  unfold flatWronskianJoint6412.Predicate20 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate1 at h5
  unfold terminalSmall.Predicate10 at h6
  unfold terminalSmall.Predicate11 at h7
  unfold terminalSmall.Predicate12 at h8
  unfold terminalSmall.Predicate13 at h9
  unfold terminalSmall.Predicate14 at h10
  unfold terminalSmall.Predicate15 at h11
  unfold terminalSmall.Predicate16 at h12
  unfold terminalSmall.Predicate20 at h13
  unfold terminalSmall.Predicate3 at h14
  unfold terminalSmall.Predicate33 at h15
  unfold terminalSmall.Predicate5 at h16
  unfold terminalSmall.Predicate9 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut10 (x : ℕ→ℚ) (h0 : CostZero1 x) (h1 : SiteTwelve x) (h2 : YFixed x) (h3 : flatWronskianJoint6412.Predicate21 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate1 x) (h6 : terminalSmall.Predicate10 x) (h7 : terminalSmall.Predicate11 x) (h8 : terminalSmall.Predicate12 x) (h9 : terminalSmall.Predicate13 x) (h10 : terminalSmall.Predicate14 x) (h11 : terminalSmall.Predicate15 x) (h12 : terminalSmall.Predicate16 x) (h13 : terminalSmall.Predicate20 x) (h14 : terminalSmall.Predicate3 x) (h15 : terminalSmall.Predicate33 x) (h16 : terminalSmall.Predicate5 x) (h17 : terminalSmall.Predicate9 x) : False := by
  unfold CostZero1 at h0
  unfold SiteTwelve at h1
  unfold YFixed at h2
  unfold flatWronskianJoint6412.Predicate21 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate1 at h5
  unfold terminalSmall.Predicate10 at h6
  unfold terminalSmall.Predicate11 at h7
  unfold terminalSmall.Predicate12 at h8
  unfold terminalSmall.Predicate13 at h9
  unfold terminalSmall.Predicate14 at h10
  unfold terminalSmall.Predicate15 at h11
  unfold terminalSmall.Predicate16 at h12
  unfold terminalSmall.Predicate20 at h13
  unfold terminalSmall.Predicate3 at h14
  unfold terminalSmall.Predicate33 at h15
  unfold terminalSmall.Predicate5 at h16
  unfold terminalSmall.Predicate9 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut11 (x : ℕ→ℚ) (h0 : CostZero1 x) (h1 : SiteTwelve x) (h2 : YFixed x) (h3 : flatWronskianJoint6412.Predicate22 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate1 x) (h6 : terminalSmall.Predicate10 x) (h7 : terminalSmall.Predicate11 x) (h8 : terminalSmall.Predicate12 x) (h9 : terminalSmall.Predicate13 x) (h10 : terminalSmall.Predicate14 x) (h11 : terminalSmall.Predicate15 x) (h12 : terminalSmall.Predicate16 x) (h13 : terminalSmall.Predicate20 x) (h14 : terminalSmall.Predicate3 x) (h15 : terminalSmall.Predicate33 x) (h16 : terminalSmall.Predicate5 x) (h17 : terminalSmall.Predicate9 x) : False := by
  unfold CostZero1 at h0
  unfold SiteTwelve at h1
  unfold YFixed at h2
  unfold flatWronskianJoint6412.Predicate22 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate1 at h5
  unfold terminalSmall.Predicate10 at h6
  unfold terminalSmall.Predicate11 at h7
  unfold terminalSmall.Predicate12 at h8
  unfold terminalSmall.Predicate13 at h9
  unfold terminalSmall.Predicate14 at h10
  unfold terminalSmall.Predicate15 at h11
  unfold terminalSmall.Predicate16 at h12
  unfold terminalSmall.Predicate20 at h13
  unfold terminalSmall.Predicate3 at h14
  unfold terminalSmall.Predicate33 at h15
  unfold terminalSmall.Predicate5 at h16
  unfold terminalSmall.Predicate9 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut12 (x : ℕ→ℚ) (h0 : SiteTwelve x) (h1 : YFixed x) (h2 : flatWronskianJoint6412.Predicate13 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate12 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate14 x) (h8 : terminalSmall.Predicate15 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate2 x) (h11 : terminalSmall.Predicate24 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate4 x) (h14 : terminalSmall.Predicate6 x) (h15 : terminalSmall.Predicate7 x) (h16 : terminalSmall.Predicate9 x) : False := by
  unfold SiteTwelve at h0
  unfold YFixed at h1
  unfold flatWronskianJoint6412.Predicate13 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate12 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate14 at h7
  unfold terminalSmall.Predicate15 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate2 at h10
  unfold terminalSmall.Predicate24 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate4 at h13
  unfold terminalSmall.Predicate6 at h14
  unfold terminalSmall.Predicate7 at h15
  unfold terminalSmall.Predicate9 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut13 (x : ℕ→ℚ) (h0 : SiteTwelve x) (h1 : YFixed x) (h2 : flatWronskianJoint6412.Predicate18 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate2 x) (h10 : terminalSmall.Predicate24 x) (h11 : terminalSmall.Predicate4 x) (h12 : terminalSmall.Predicate5 x) (h13 : terminalSmall.Predicate6 x) (h14 : terminalSmall.Predicate7 x) (h15 : terminalSmall.Predicate8 x) (h16 : terminalSmall.Predicate9 x) : False := by
  unfold SiteTwelve at h0
  unfold YFixed at h1
  unfold flatWronskianJoint6412.Predicate18 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate2 at h9
  unfold terminalSmall.Predicate24 at h10
  unfold terminalSmall.Predicate4 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate6 at h13
  unfold terminalSmall.Predicate7 at h14
  unfold terminalSmall.Predicate8 at h15
  unfold terminalSmall.Predicate9 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut14 (x : ℕ→ℚ) (h0 : CostZero1 x) (h1 : SiteTwelve x) (h2 : YFixed x) (h3 : flatWronskianJoint6412.Predicate19 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate1 x) (h6 : terminalSmall.Predicate10 x) (h7 : terminalSmall.Predicate11 x) (h8 : terminalSmall.Predicate12 x) (h9 : terminalSmall.Predicate13 x) (h10 : terminalSmall.Predicate14 x) (h11 : terminalSmall.Predicate15 x) (h12 : terminalSmall.Predicate16 x) (h13 : terminalSmall.Predicate24 x) (h14 : terminalSmall.Predicate3 x) (h15 : terminalSmall.Predicate33 x) (h16 : terminalSmall.Predicate5 x) (h17 : terminalSmall.Predicate9 x) : False := by
  unfold CostZero1 at h0
  unfold SiteTwelve at h1
  unfold YFixed at h2
  unfold flatWronskianJoint6412.Predicate19 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate1 at h5
  unfold terminalSmall.Predicate10 at h6
  unfold terminalSmall.Predicate11 at h7
  unfold terminalSmall.Predicate12 at h8
  unfold terminalSmall.Predicate13 at h9
  unfold terminalSmall.Predicate14 at h10
  unfold terminalSmall.Predicate15 at h11
  unfold terminalSmall.Predicate16 at h12
  unfold terminalSmall.Predicate24 at h13
  unfold terminalSmall.Predicate3 at h14
  unfold terminalSmall.Predicate33 at h15
  unfold terminalSmall.Predicate5 at h16
  unfold terminalSmall.Predicate9 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut15 (x : ℕ→ℚ) (h0 : CostZero1 x) (h1 : SiteTwelve x) (h2 : YFixed x) (h3 : flatWronskianJoint6412.Predicate20 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate1 x) (h6 : terminalSmall.Predicate10 x) (h7 : terminalSmall.Predicate11 x) (h8 : terminalSmall.Predicate12 x) (h9 : terminalSmall.Predicate13 x) (h10 : terminalSmall.Predicate14 x) (h11 : terminalSmall.Predicate15 x) (h12 : terminalSmall.Predicate16 x) (h13 : terminalSmall.Predicate24 x) (h14 : terminalSmall.Predicate3 x) (h15 : terminalSmall.Predicate33 x) (h16 : terminalSmall.Predicate5 x) (h17 : terminalSmall.Predicate9 x) : False := by
  unfold CostZero1 at h0
  unfold SiteTwelve at h1
  unfold YFixed at h2
  unfold flatWronskianJoint6412.Predicate20 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate1 at h5
  unfold terminalSmall.Predicate10 at h6
  unfold terminalSmall.Predicate11 at h7
  unfold terminalSmall.Predicate12 at h8
  unfold terminalSmall.Predicate13 at h9
  unfold terminalSmall.Predicate14 at h10
  unfold terminalSmall.Predicate15 at h11
  unfold terminalSmall.Predicate16 at h12
  unfold terminalSmall.Predicate24 at h13
  unfold terminalSmall.Predicate3 at h14
  unfold terminalSmall.Predicate33 at h15
  unfold terminalSmall.Predicate5 at h16
  unfold terminalSmall.Predicate9 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut16 (x : ℕ→ℚ) (h0 : CostZero1 x) (h1 : SiteTwelve x) (h2 : YFixed x) (h3 : flatWronskianJoint6412.Predicate21 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate1 x) (h6 : terminalSmall.Predicate10 x) (h7 : terminalSmall.Predicate11 x) (h8 : terminalSmall.Predicate12 x) (h9 : terminalSmall.Predicate13 x) (h10 : terminalSmall.Predicate14 x) (h11 : terminalSmall.Predicate15 x) (h12 : terminalSmall.Predicate16 x) (h13 : terminalSmall.Predicate24 x) (h14 : terminalSmall.Predicate3 x) (h15 : terminalSmall.Predicate33 x) (h16 : terminalSmall.Predicate5 x) (h17 : terminalSmall.Predicate9 x) : False := by
  unfold CostZero1 at h0
  unfold SiteTwelve at h1
  unfold YFixed at h2
  unfold flatWronskianJoint6412.Predicate21 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate1 at h5
  unfold terminalSmall.Predicate10 at h6
  unfold terminalSmall.Predicate11 at h7
  unfold terminalSmall.Predicate12 at h8
  unfold terminalSmall.Predicate13 at h9
  unfold terminalSmall.Predicate14 at h10
  unfold terminalSmall.Predicate15 at h11
  unfold terminalSmall.Predicate16 at h12
  unfold terminalSmall.Predicate24 at h13
  unfold terminalSmall.Predicate3 at h14
  unfold terminalSmall.Predicate33 at h15
  unfold terminalSmall.Predicate5 at h16
  unfold terminalSmall.Predicate9 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut17 (x : ℕ→ℚ) (h0 : CostZero1 x) (h1 : SiteTwelve x) (h2 : YFixed x) (h3 : flatWronskianJoint6412.Predicate22 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate1 x) (h6 : terminalSmall.Predicate10 x) (h7 : terminalSmall.Predicate11 x) (h8 : terminalSmall.Predicate12 x) (h9 : terminalSmall.Predicate13 x) (h10 : terminalSmall.Predicate14 x) (h11 : terminalSmall.Predicate15 x) (h12 : terminalSmall.Predicate16 x) (h13 : terminalSmall.Predicate24 x) (h14 : terminalSmall.Predicate3 x) (h15 : terminalSmall.Predicate33 x) (h16 : terminalSmall.Predicate5 x) (h17 : terminalSmall.Predicate9 x) : False := by
  unfold CostZero1 at h0
  unfold SiteTwelve at h1
  unfold YFixed at h2
  unfold flatWronskianJoint6412.Predicate22 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate1 at h5
  unfold terminalSmall.Predicate10 at h6
  unfold terminalSmall.Predicate11 at h7
  unfold terminalSmall.Predicate12 at h8
  unfold terminalSmall.Predicate13 at h9
  unfold terminalSmall.Predicate14 at h10
  unfold terminalSmall.Predicate15 at h11
  unfold terminalSmall.Predicate16 at h12
  unfold terminalSmall.Predicate24 at h13
  unfold terminalSmall.Predicate3 at h14
  unfold terminalSmall.Predicate33 at h15
  unfold terminalSmall.Predicate5 at h16
  unfold terminalSmall.Predicate9 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
theorem exclude (x : ℕ→ℚ) (z : TerminalComparisonRows x)
    (rd : terminalTransportLoss.Predicate17 x) (re : terminalTransportLoss.Predicate26 x)
    (rf : terminalTransportLoss.Predicate28 x) (rg : terminalTransportLoss.Predicate1350 x)
    (rh : terminalTransportLoss.Predicate1351 x) (ri : terminalTransportLoss.Predicate1352 x)
    (a102 : Aux102 x) (a105 : Aux105 x) (a107 : Aux107 x) (a109 : Aux109 x) (price : flatWronskianJoint6412.PriceFailure x)  (extraSiteTwelve : SiteTwelve x) (extraYFixed : YFixed x) (extraCostZero1 : CostZero1 x) : False := by
  rcases z.first with a0|a0
  · rcases z.shifted with a1|a1
    · rcases price with a2|a2|a2|a2|a2|a2
      · exact r3cut0 x extraSiteTwelve extraYFixed a2 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a1 z.base4 z.base6 z.base7 z.base8 z.base9
      · exact r3cut1 x extraSiteTwelve extraYFixed a2 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a1 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9
      · exact r3cut2 x extraCostZero1 extraSiteTwelve extraYFixed a2 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a1 z.base5 z.base8 z.base9
      · exact r3cut3 x extraCostZero1 extraSiteTwelve extraYFixed a2 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a1 z.base5 z.base8 z.base9
      · exact r3cut4 x extraCostZero1 extraSiteTwelve extraYFixed a2 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a1 z.base5 z.base8 z.base9
      · exact r3cut5 x extraCostZero1 extraSiteTwelve extraYFixed a2 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a1 z.base5 z.base8 z.base9
    · rcases price with a2|a2|a2|a2|a2|a2
      · exact r3cut6 x extraSiteTwelve extraYFixed a2 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a1 z.base4 z.base6 z.base7 z.base9
      · exact r3cut7 x extraSiteTwelve extraYFixed a2 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base16 z.base2 a0 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9
      · exact r3cut8 x extraCostZero1 extraSiteTwelve extraYFixed a2 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a1 z.base5 z.base9
      · exact r3cut9 x extraCostZero1 extraSiteTwelve extraYFixed a2 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a1 z.base5 z.base9
      · exact r3cut10 x extraCostZero1 extraSiteTwelve extraYFixed a2 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a1 z.base5 z.base9
      · exact r3cut11 x extraCostZero1 extraSiteTwelve extraYFixed a2 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a1 z.base5 z.base9
  · rcases z.shifted with a1|a1
    · rcases price with a2|a2|a2|a2|a2|a2
      · exact r3cut0 x extraSiteTwelve extraYFixed a2 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a1 z.base4 z.base6 z.base7 z.base8 z.base9
      · exact r3cut1 x extraSiteTwelve extraYFixed a2 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a1 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9
      · exact r3cut2 x extraCostZero1 extraSiteTwelve extraYFixed a2 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a1 z.base5 z.base8 z.base9
      · exact r3cut3 x extraCostZero1 extraSiteTwelve extraYFixed a2 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a1 z.base5 z.base8 z.base9
      · exact r3cut4 x extraCostZero1 extraSiteTwelve extraYFixed a2 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a1 z.base5 z.base8 z.base9
      · exact r3cut5 x extraCostZero1 extraSiteTwelve extraYFixed a2 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a1 z.base5 z.base8 z.base9
    · rcases price with a2|a2|a2|a2|a2|a2
      · exact r3cut12 x extraSiteTwelve extraYFixed a2 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a1 z.base4 z.base6 z.base7 z.base9
      · exact r3cut13 x extraSiteTwelve extraYFixed a2 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9
      · exact r3cut14 x extraCostZero1 extraSiteTwelve extraYFixed a2 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a1 z.base5 z.base9
      · exact r3cut15 x extraCostZero1 extraSiteTwelve extraYFixed a2 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a1 z.base5 z.base9
      · exact r3cut16 x extraCostZero1 extraSiteTwelve extraYFixed a2 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a1 z.base5 z.base9
      · exact r3cut17 x extraCostZero1 extraSiteTwelve extraYFixed a2 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a1 z.base5 z.base9

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.PXLJointTwelve6416
