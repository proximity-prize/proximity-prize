import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaTerminalPhysical
import ProximityPrize.SubmissionBinaryLower.BetaKernelTerminalTransportLossRows
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.transportLossCutsNative6412
def Aux100 (x : ℕ→ℚ) : Prop := 0≤x 1
def Aux101 (x : ℕ→ℚ) : Prop := x 2≤5540540
def Aux106 (x : ℕ→ℚ) : Prop := x 2≤5518542+2*x 6
def HighCost0 (x : ℕ→ℚ) : Prop := 48*(524288+(x 18-x 19)/2-x 14) ≤ 16*x 10+51*(x 17+x 19)+44*(x 15-2*x 19)+10*(1048576+x 13-x 11-x 10)+(-86)*x 6+40*x 5+60*x 4
def HighCost1 (x : ℕ→ℚ) : Prop := 48*(524288+(x 18-x 19)/2-x 14) ≤ 16*x 10+51*(x 17+x 19)+34*(x 15-2*x 19)+10*(1048576+x 13-x 11-x 10)+(-76)*x 6+50*x 5+70*x 4
private theorem r3cut0 (x : ℕ→ℚ) (h0 : Aux100 x) (h1 : flatWronskian.Predicate13 x) (h2 : terminalSmall.Predicate2 x) (h3 : terminalSmall.Predicate4 x) (h4 : terminalSmall.Predicate6 x) (h5 : terminalSmall.Predicate7 x) : False := by
  unfold Aux100 at h0
  unfold flatWronskian.Predicate13 at h1
  unfold terminalSmall.Predicate2 at h2
  unfold terminalSmall.Predicate4 at h3
  unfold terminalSmall.Predicate6 at h4
  unfold terminalSmall.Predicate7 at h5
  linarith only [h0, h1, h2, h3, h4, h5]
private theorem r3cut1 (x : ℕ→ℚ) (h0 : Aux100 x) (h1 : Aux106 x) (h2 : flatWronskian.Predicate18 x) (h3 : terminalSmall.Predicate2 x) (h4 : terminalSmall.Predicate4 x) (h5 : terminalSmall.Predicate6 x) (h6 : terminalSmall.Predicate7 x) : False := by
  unfold Aux100 at h0
  unfold Aux106 at h1
  unfold flatWronskian.Predicate18 at h2
  unfold terminalSmall.Predicate2 at h3
  unfold terminalSmall.Predicate4 at h4
  unfold terminalSmall.Predicate6 at h5
  unfold terminalSmall.Predicate7 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]
private theorem r3cut2 (x : ℕ→ℚ) (h0 : Aux100 x) (h1 : terminalSmall.Predicate19 x) (h2 : terminalSmall.Predicate2 x) (h3 : terminalSmall.Predicate4 x) (h4 : terminalSmall.Predicate6 x) (h5 : terminalSmall.Predicate7 x) : False := by
  unfold Aux100 at h0
  unfold terminalSmall.Predicate19 at h1
  unfold terminalSmall.Predicate2 at h2
  unfold terminalSmall.Predicate4 at h3
  unfold terminalSmall.Predicate6 at h4
  unfold terminalSmall.Predicate7 at h5
  linarith only [h0, h1, h2, h3, h4, h5]
private theorem r3cut3 (x : ℕ→ℚ) (h0 : Aux100 x) (h1 : flatWronskian.Predicate19 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate2 x) (h4 : terminalSmall.Predicate25 x) (h5 : terminalSmall.Predicate4 x) (h6 : terminalSmall.Predicate5 x) : False := by
  unfold Aux100 at h0
  unfold flatWronskian.Predicate19 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate2 at h3
  unfold terminalSmall.Predicate25 at h4
  unfold terminalSmall.Predicate4 at h5
  unfold terminalSmall.Predicate5 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]
private theorem r3cut4 (x : ℕ→ℚ) (h0 : HighCost0 x) (h1 : HighCost1 x) (h2 : flatWronskian.Predicate19 x) (h3 : flatWronskianNative6412.Predicate13 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate15 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate2 x) (h11 : terminalSmall.Predicate32 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate8 x) (h15 : terminalSmall.Predicate9 x) : False := by
  unfold HighCost0 at h0
  unfold HighCost1 at h1
  unfold flatWronskian.Predicate19 at h2
  unfold flatWronskianNative6412.Predicate13 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate15 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate2 at h10
  unfold terminalSmall.Predicate32 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate8 at h14
  unfold terminalSmall.Predicate9 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut5 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate19 x) (h1 : flatWronskianNative6412.Predicate18 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate15 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate32 x) (h10 : terminalSmall.Predicate4 x) (h11 : terminalSmall.Predicate5 x) (h12 : terminalSmall.Predicate8 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold flatWronskian.Predicate19 at h0
  unfold flatWronskianNative6412.Predicate18 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate32 at h9
  unfold terminalSmall.Predicate4 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate8 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate1352 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem r3cut6 (x : ℕ→ℚ) (h0 : Aux106 x) (h1 : HighCost0 x) (h2 : HighCost1 x) (h3 : flatWronskianNative6412.Predicate19 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate15 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate3 x) (h11 : terminalSmall.Predicate32 x) (h12 : terminalSmall.Predicate5 x) (h13 : terminalSmall.Predicate8 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold HighCost0 at h1
  unfold HighCost1 at h2
  unfold flatWronskianNative6412.Predicate19 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate15 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate3 at h10
  unfold terminalSmall.Predicate32 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate8 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut7 (x : ℕ→ℚ) (h0 : Aux106 x) (h1 : HighCost0 x) (h2 : HighCost1 x) (h3 : flatWronskianNative6412.Predicate20 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate15 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate3 x) (h11 : terminalSmall.Predicate32 x) (h12 : terminalSmall.Predicate5 x) (h13 : terminalSmall.Predicate8 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold HighCost0 at h1
  unfold HighCost1 at h2
  unfold flatWronskianNative6412.Predicate20 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate15 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate3 at h10
  unfold terminalSmall.Predicate32 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate8 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut8 (x : ℕ→ℚ) (h0 : Aux106 x) (h1 : HighCost0 x) (h2 : HighCost1 x) (h3 : flatWronskianNative6412.Predicate21 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate15 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate3 x) (h11 : terminalSmall.Predicate32 x) (h12 : terminalSmall.Predicate5 x) (h13 : terminalSmall.Predicate8 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold HighCost0 at h1
  unfold HighCost1 at h2
  unfold flatWronskianNative6412.Predicate21 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate15 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate3 at h10
  unfold terminalSmall.Predicate32 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate8 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut9 (x : ℕ→ℚ) (h0 : Aux106 x) (h1 : HighCost0 x) (h2 : HighCost1 x) (h3 : flatWronskianNative6412.Predicate22 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate15 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate3 x) (h11 : terminalSmall.Predicate32 x) (h12 : terminalSmall.Predicate5 x) (h13 : terminalSmall.Predicate8 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold HighCost0 at h1
  unfold HighCost1 at h2
  unfold flatWronskianNative6412.Predicate22 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate15 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate3 at h10
  unfold terminalSmall.Predicate32 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate8 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut10 (x : ℕ→ℚ) (h0 : Aux100 x) (h1 : flatWronskian.Predicate20 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate2 x) (h4 : terminalSmall.Predicate25 x) (h5 : terminalSmall.Predicate4 x) (h6 : terminalSmall.Predicate5 x) : False := by
  unfold Aux100 at h0
  unfold flatWronskian.Predicate20 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate2 at h3
  unfold terminalSmall.Predicate25 at h4
  unfold terminalSmall.Predicate4 at h5
  unfold terminalSmall.Predicate5 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]
private theorem r3cut11 (x : ℕ→ℚ) (h0 : HighCost0 x) (h1 : HighCost1 x) (h2 : flatWronskian.Predicate20 x) (h3 : flatWronskianNative6412.Predicate13 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate15 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate2 x) (h11 : terminalSmall.Predicate32 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate8 x) (h15 : terminalSmall.Predicate9 x) : False := by
  unfold HighCost0 at h0
  unfold HighCost1 at h1
  unfold flatWronskian.Predicate20 at h2
  unfold flatWronskianNative6412.Predicate13 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate15 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate2 at h10
  unfold terminalSmall.Predicate32 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate8 at h14
  unfold terminalSmall.Predicate9 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut12 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate18 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate15 x) (h6 : terminalSmall.Predicate16 x) (h7 : terminalSmall.Predicate2 x) (h8 : terminalSmall.Predicate26 x) (h9 : terminalSmall.Predicate32 x) (h10 : terminalSmall.Predicate4 x) (h11 : terminalSmall.Predicate5 x) (h12 : terminalSmall.Predicate8 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold flatWronskianNative6412.Predicate18 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate15 at h5
  unfold terminalSmall.Predicate16 at h6
  unfold terminalSmall.Predicate2 at h7
  unfold terminalSmall.Predicate26 at h8
  unfold terminalSmall.Predicate32 at h9
  unfold terminalSmall.Predicate4 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate8 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate1352 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem r3cut13 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate20 x) (h1 : flatWronskianNative6412.Predicate18 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate15 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate32 x) (h10 : terminalSmall.Predicate4 x) (h11 : terminalSmall.Predicate5 x) (h12 : terminalSmall.Predicate8 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold flatWronskian.Predicate20 at h0
  unfold flatWronskianNative6412.Predicate18 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate32 at h9
  unfold terminalSmall.Predicate4 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate8 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate1352 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem r3cut14 (x : ℕ→ℚ) (h0 : Aux100 x) (h1 : flatWronskian.Predicate21 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate2 x) (h4 : terminalSmall.Predicate25 x) (h5 : terminalSmall.Predicate4 x) (h6 : terminalSmall.Predicate5 x) : False := by
  unfold Aux100 at h0
  unfold flatWronskian.Predicate21 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate2 at h3
  unfold terminalSmall.Predicate25 at h4
  unfold terminalSmall.Predicate4 at h5
  unfold terminalSmall.Predicate5 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]
private theorem r3cut15 (x : ℕ→ℚ) (h0 : HighCost0 x) (h1 : HighCost1 x) (h2 : flatWronskianNative6412.Predicate13 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate10 x) (h5 : terminalSmall.Predicate11 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate2 x) (h10 : terminalSmall.Predicate26 x) (h11 : terminalSmall.Predicate32 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate8 x) (h15 : terminalSmall.Predicate9 x) : False := by
  unfold HighCost0 at h0
  unfold HighCost1 at h1
  unfold flatWronskianNative6412.Predicate13 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate10 at h4
  unfold terminalSmall.Predicate11 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate2 at h9
  unfold terminalSmall.Predicate26 at h10
  unfold terminalSmall.Predicate32 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate8 at h14
  unfold terminalSmall.Predicate9 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut16 (x : ℕ→ℚ) (h0 : HighCost0 x) (h1 : HighCost1 x) (h2 : flatWronskianNative6412.Predicate13 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate10 x) (h5 : terminalSmall.Predicate11 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate2 x) (h10 : terminalSmall.Predicate27 x) (h11 : terminalSmall.Predicate32 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate8 x) (h15 : terminalSmall.Predicate9 x) : False := by
  unfold HighCost0 at h0
  unfold HighCost1 at h1
  unfold flatWronskianNative6412.Predicate13 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate10 at h4
  unfold terminalSmall.Predicate11 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate2 at h9
  unfold terminalSmall.Predicate27 at h10
  unfold terminalSmall.Predicate32 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate8 at h14
  unfold terminalSmall.Predicate9 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut17 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate18 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate15 x) (h6 : terminalSmall.Predicate16 x) (h7 : terminalSmall.Predicate2 x) (h8 : terminalSmall.Predicate27 x) (h9 : terminalSmall.Predicate32 x) (h10 : terminalSmall.Predicate4 x) (h11 : terminalSmall.Predicate5 x) (h12 : terminalSmall.Predicate8 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold flatWronskianNative6412.Predicate18 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate15 at h5
  unfold terminalSmall.Predicate16 at h6
  unfold terminalSmall.Predicate2 at h7
  unfold terminalSmall.Predicate27 at h8
  unfold terminalSmall.Predicate32 at h9
  unfold terminalSmall.Predicate4 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate8 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate1352 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem r3cut18 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate21 x) (h1 : flatWronskianNative6412.Predicate13 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate15 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate32 x) (h10 : terminalSmall.Predicate4 x) (h11 : terminalSmall.Predicate5 x) (h12 : terminalSmall.Predicate8 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold flatWronskian.Predicate21 at h0
  unfold flatWronskianNative6412.Predicate13 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate32 at h9
  unfold terminalSmall.Predicate4 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate8 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate1352 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem r3cut19 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate21 x) (h1 : flatWronskianNative6412.Predicate18 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate15 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate32 x) (h10 : terminalSmall.Predicate4 x) (h11 : terminalSmall.Predicate5 x) (h12 : terminalSmall.Predicate8 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold flatWronskian.Predicate21 at h0
  unfold flatWronskianNative6412.Predicate18 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate32 at h9
  unfold terminalSmall.Predicate4 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate8 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate1352 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem r3cut20 (x : ℕ→ℚ) (h0 : Aux100 x) (h1 : flatWronskian.Predicate22 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate2 x) (h4 : terminalSmall.Predicate25 x) (h5 : terminalSmall.Predicate4 x) (h6 : terminalSmall.Predicate5 x) : False := by
  unfold Aux100 at h0
  unfold flatWronskian.Predicate22 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate2 at h3
  unfold terminalSmall.Predicate25 at h4
  unfold terminalSmall.Predicate4 at h5
  unfold terminalSmall.Predicate5 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]
private theorem r3cut21 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate13 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate15 x) (h6 : terminalSmall.Predicate16 x) (h7 : terminalSmall.Predicate2 x) (h8 : terminalSmall.Predicate28 x) (h9 : terminalSmall.Predicate32 x) (h10 : terminalSmall.Predicate4 x) (h11 : terminalSmall.Predicate5 x) (h12 : terminalSmall.Predicate8 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold flatWronskianNative6412.Predicate13 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate15 at h5
  unfold terminalSmall.Predicate16 at h6
  unfold terminalSmall.Predicate2 at h7
  unfold terminalSmall.Predicate28 at h8
  unfold terminalSmall.Predicate32 at h9
  unfold terminalSmall.Predicate4 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate8 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate1352 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem r3cut22 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate18 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate15 x) (h6 : terminalSmall.Predicate16 x) (h7 : terminalSmall.Predicate2 x) (h8 : terminalSmall.Predicate28 x) (h9 : terminalSmall.Predicate32 x) (h10 : terminalSmall.Predicate4 x) (h11 : terminalSmall.Predicate5 x) (h12 : terminalSmall.Predicate8 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold flatWronskianNative6412.Predicate18 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate15 at h5
  unfold terminalSmall.Predicate16 at h6
  unfold terminalSmall.Predicate2 at h7
  unfold terminalSmall.Predicate28 at h8
  unfold terminalSmall.Predicate32 at h9
  unfold terminalSmall.Predicate4 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate8 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate1352 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem r3cut23 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate22 x) (h1 : flatWronskianNative6412.Predicate13 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate15 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate32 x) (h10 : terminalSmall.Predicate4 x) (h11 : terminalSmall.Predicate5 x) (h12 : terminalSmall.Predicate8 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold flatWronskian.Predicate22 at h0
  unfold flatWronskianNative6412.Predicate13 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate32 at h9
  unfold terminalSmall.Predicate4 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate8 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate1352 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem r3cut24 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate22 x) (h1 : flatWronskianNative6412.Predicate18 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate15 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate32 x) (h10 : terminalSmall.Predicate4 x) (h11 : terminalSmall.Predicate5 x) (h12 : terminalSmall.Predicate8 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold flatWronskian.Predicate22 at h0
  unfold flatWronskianNative6412.Predicate18 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate32 at h9
  unfold terminalSmall.Predicate4 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate8 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate1352 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem r3cut25 (x : ℕ→ℚ) (h0 : HighCost1 x) (h1 : flatWronskian.Predicate19 x) (h2 : flatWronskianNative6412.Predicate13 x) (h3 : terminalLog.Predicate20 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate14 x) (h8 : terminalSmall.Predicate15 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate17 x) (h11 : terminalSmall.Predicate2 x) (h12 : terminalSmall.Predicate34 x) (h13 : terminalSmall.Predicate4 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate28 x) : False := by
  unfold HighCost1 at h0
  unfold flatWronskian.Predicate19 at h1
  unfold flatWronskianNative6412.Predicate13 at h2
  unfold terminalLog.Predicate20 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate14 at h7
  unfold terminalSmall.Predicate15 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate17 at h10
  unfold terminalSmall.Predicate2 at h11
  unfold terminalSmall.Predicate34 at h12
  unfold terminalSmall.Predicate4 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate28 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut26 (x : ℕ→ℚ) (h0 : HighCost1 x) (h1 : flatWronskian.Predicate19 x) (h2 : flatWronskianNative6412.Predicate18 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate10 x) (h5 : terminalSmall.Predicate11 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate14 x) (h8 : terminalSmall.Predicate15 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate2 x) (h11 : terminalSmall.Predicate20 x) (h12 : terminalSmall.Predicate34 x) (h13 : terminalSmall.Predicate4 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate8 x) (h16 : terminalSmall.Predicate9 x) : False := by
  unfold HighCost1 at h0
  unfold flatWronskian.Predicate19 at h1
  unfold flatWronskianNative6412.Predicate18 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate10 at h4
  unfold terminalSmall.Predicate11 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate14 at h7
  unfold terminalSmall.Predicate15 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate2 at h10
  unfold terminalSmall.Predicate20 at h11
  unfold terminalSmall.Predicate34 at h12
  unfold terminalSmall.Predicate4 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate8 at h15
  unfold terminalSmall.Predicate9 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut27 (x : ℕ→ℚ) (h0 : Aux106 x) (h1 : HighCost0 x) (h2 : HighCost1 x) (h3 : flatWronskianNative6412.Predicate19 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate14 x) (h9 : terminalSmall.Predicate15 x) (h10 : terminalSmall.Predicate16 x) (h11 : terminalSmall.Predicate20 x) (h12 : terminalSmall.Predicate3 x) (h13 : terminalSmall.Predicate33 x) (h14 : terminalSmall.Predicate34 x) (h15 : terminalSmall.Predicate5 x) (h16 : terminalSmall.Predicate9 x) (h17 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold HighCost0 at h1
  unfold HighCost1 at h2
  unfold flatWronskianNative6412.Predicate19 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate15 at h9
  unfold terminalSmall.Predicate16 at h10
  unfold terminalSmall.Predicate20 at h11
  unfold terminalSmall.Predicate3 at h12
  unfold terminalSmall.Predicate33 at h13
  unfold terminalSmall.Predicate34 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate9 at h16
  unfold terminalTransportLoss.Predicate1352 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut28 (x : ℕ→ℚ) (h0 : Aux106 x) (h1 : HighCost0 x) (h2 : HighCost1 x) (h3 : flatWronskianNative6412.Predicate20 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate14 x) (h9 : terminalSmall.Predicate15 x) (h10 : terminalSmall.Predicate16 x) (h11 : terminalSmall.Predicate20 x) (h12 : terminalSmall.Predicate3 x) (h13 : terminalSmall.Predicate33 x) (h14 : terminalSmall.Predicate34 x) (h15 : terminalSmall.Predicate5 x) (h16 : terminalSmall.Predicate9 x) (h17 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold HighCost0 at h1
  unfold HighCost1 at h2
  unfold flatWronskianNative6412.Predicate20 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate15 at h9
  unfold terminalSmall.Predicate16 at h10
  unfold terminalSmall.Predicate20 at h11
  unfold terminalSmall.Predicate3 at h12
  unfold terminalSmall.Predicate33 at h13
  unfold terminalSmall.Predicate34 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate9 at h16
  unfold terminalTransportLoss.Predicate1352 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut29 (x : ℕ→ℚ) (h0 : Aux106 x) (h1 : HighCost0 x) (h2 : HighCost1 x) (h3 : flatWronskianNative6412.Predicate21 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate14 x) (h9 : terminalSmall.Predicate15 x) (h10 : terminalSmall.Predicate16 x) (h11 : terminalSmall.Predicate20 x) (h12 : terminalSmall.Predicate3 x) (h13 : terminalSmall.Predicate33 x) (h14 : terminalSmall.Predicate34 x) (h15 : terminalSmall.Predicate5 x) (h16 : terminalSmall.Predicate9 x) (h17 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold HighCost0 at h1
  unfold HighCost1 at h2
  unfold flatWronskianNative6412.Predicate21 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate15 at h9
  unfold terminalSmall.Predicate16 at h10
  unfold terminalSmall.Predicate20 at h11
  unfold terminalSmall.Predicate3 at h12
  unfold terminalSmall.Predicate33 at h13
  unfold terminalSmall.Predicate34 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate9 at h16
  unfold terminalTransportLoss.Predicate1352 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut30 (x : ℕ→ℚ) (h0 : Aux106 x) (h1 : HighCost0 x) (h2 : HighCost1 x) (h3 : flatWronskianNative6412.Predicate22 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate14 x) (h9 : terminalSmall.Predicate15 x) (h10 : terminalSmall.Predicate16 x) (h11 : terminalSmall.Predicate20 x) (h12 : terminalSmall.Predicate3 x) (h13 : terminalSmall.Predicate33 x) (h14 : terminalSmall.Predicate34 x) (h15 : terminalSmall.Predicate5 x) (h16 : terminalSmall.Predicate9 x) (h17 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold HighCost0 at h1
  unfold HighCost1 at h2
  unfold flatWronskianNative6412.Predicate22 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate15 at h9
  unfold terminalSmall.Predicate16 at h10
  unfold terminalSmall.Predicate20 at h11
  unfold terminalSmall.Predicate3 at h12
  unfold terminalSmall.Predicate33 at h13
  unfold terminalSmall.Predicate34 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate9 at h16
  unfold terminalTransportLoss.Predicate1352 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut31 (x : ℕ→ℚ) (h0 : HighCost0 x) (h1 : flatWronskian.Predicate20 x) (h2 : flatWronskianNative6412.Predicate13 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate10 x) (h5 : terminalSmall.Predicate11 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate2 x) (h10 : terminalSmall.Predicate33 x) (h11 : terminalSmall.Predicate34 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1351 x) (h16 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold HighCost0 at h0
  unfold flatWronskian.Predicate20 at h1
  unfold flatWronskianNative6412.Predicate13 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate10 at h4
  unfold terminalSmall.Predicate11 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate2 at h9
  unfold terminalSmall.Predicate33 at h10
  unfold terminalSmall.Predicate34 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1351 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut32 (x : ℕ→ℚ) (h0 : HighCost0 x) (h1 : flatWronskian.Predicate20 x) (h2 : flatWronskianNative6412.Predicate18 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate10 x) (h5 : terminalSmall.Predicate11 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate2 x) (h10 : terminalSmall.Predicate33 x) (h11 : terminalSmall.Predicate34 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate8 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1351 x) : False := by
  unfold HighCost0 at h0
  unfold flatWronskian.Predicate20 at h1
  unfold flatWronskianNative6412.Predicate18 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate10 at h4
  unfold terminalSmall.Predicate11 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate2 at h9
  unfold terminalSmall.Predicate33 at h10
  unfold terminalSmall.Predicate34 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate8 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1351 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut33 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate13 x) (h1 : terminalLog.Predicate20 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate2 x) (h10 : terminalSmall.Predicate26 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate34 x) (h13 : terminalSmall.Predicate4 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1351 x) (h17 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold flatWronskianNative6412.Predicate13 at h0
  unfold terminalLog.Predicate20 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate2 at h9
  unfold terminalSmall.Predicate26 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate34 at h12
  unfold terminalSmall.Predicate4 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1351 at h16
  unfold terminalTransportLoss.Predicate1352 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut34 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate18 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate14 x) (h4 : terminalSmall.Predicate15 x) (h5 : terminalSmall.Predicate16 x) (h6 : terminalSmall.Predicate17 x) (h7 : terminalSmall.Predicate2 x) (h8 : terminalSmall.Predicate20 x) (h9 : terminalSmall.Predicate26 x) (h10 : terminalSmall.Predicate34 x) (h11 : terminalSmall.Predicate4 x) (h12 : terminalSmall.Predicate5 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate1352 x) (h15 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate18 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate14 at h3
  unfold terminalSmall.Predicate15 at h4
  unfold terminalSmall.Predicate16 at h5
  unfold terminalSmall.Predicate17 at h6
  unfold terminalSmall.Predicate2 at h7
  unfold terminalSmall.Predicate20 at h8
  unfold terminalSmall.Predicate26 at h9
  unfold terminalSmall.Predicate34 at h10
  unfold terminalSmall.Predicate4 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate1352 at h14
  unfold terminalTransportLoss.Predicate28 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut35 (x : ℕ→ℚ) (h0 : HighCost0 x) (h1 : flatWronskianNative6412.Predicate13 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate15 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate27 x) (h10 : terminalSmall.Predicate33 x) (h11 : terminalSmall.Predicate34 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1351 x) (h16 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold HighCost0 at h0
  unfold flatWronskianNative6412.Predicate13 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate27 at h9
  unfold terminalSmall.Predicate33 at h10
  unfold terminalSmall.Predicate34 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1351 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut36 (x : ℕ→ℚ) (h0 : HighCost0 x) (h1 : flatWronskianNative6412.Predicate18 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate15 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate27 x) (h10 : terminalSmall.Predicate33 x) (h11 : terminalSmall.Predicate34 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate8 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1351 x) : False := by
  unfold HighCost0 at h0
  unfold flatWronskianNative6412.Predicate18 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate27 at h9
  unfold terminalSmall.Predicate33 at h10
  unfold terminalSmall.Predicate34 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate8 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1351 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut37 (x : ℕ→ℚ) (h0 : HighCost1 x) (h1 : flatWronskian.Predicate21 x) (h2 : flatWronskianNative6412.Predicate13 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate10 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate17 x) (h10 : terminalSmall.Predicate2 x) (h11 : terminalSmall.Predicate20 x) (h12 : terminalSmall.Predicate34 x) (h13 : terminalSmall.Predicate4 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold HighCost1 at h0
  unfold flatWronskian.Predicate21 at h1
  unfold flatWronskianNative6412.Predicate13 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate10 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate17 at h9
  unfold terminalSmall.Predicate2 at h10
  unfold terminalSmall.Predicate20 at h11
  unfold terminalSmall.Predicate34 at h12
  unfold terminalSmall.Predicate4 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut38 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate21 x) (h1 : flatWronskianNative6412.Predicate18 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate2 x) (h10 : terminalSmall.Predicate20 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate34 x) (h13 : terminalSmall.Predicate4 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1351 x) (h17 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold flatWronskian.Predicate21 at h0
  unfold flatWronskianNative6412.Predicate18 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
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
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1351 at h16
  unfold terminalTransportLoss.Predicate1352 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut39 (x : ℕ→ℚ) (h0 : HighCost1 x) (h1 : flatWronskianNative6412.Predicate13 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate14 x) (h6 : terminalSmall.Predicate15 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate17 x) (h9 : terminalSmall.Predicate2 x) (h10 : terminalSmall.Predicate20 x) (h11 : terminalSmall.Predicate28 x) (h12 : terminalSmall.Predicate34 x) (h13 : terminalSmall.Predicate4 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold HighCost1 at h0
  unfold flatWronskianNative6412.Predicate13 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate14 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate17 at h8
  unfold terminalSmall.Predicate2 at h9
  unfold terminalSmall.Predicate20 at h10
  unfold terminalSmall.Predicate28 at h11
  unfold terminalSmall.Predicate34 at h12
  unfold terminalSmall.Predicate4 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut40 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate18 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate14 x) (h6 : terminalSmall.Predicate15 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate20 x) (h10 : terminalSmall.Predicate28 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate34 x) (h13 : terminalSmall.Predicate4 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1351 x) (h17 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold flatWronskianNative6412.Predicate18 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate14 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate20 at h9
  unfold terminalSmall.Predicate28 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate34 at h12
  unfold terminalSmall.Predicate4 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1351 at h16
  unfold terminalTransportLoss.Predicate1352 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut41 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate22 x) (h1 : flatWronskianNative6412.Predicate13 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate14 x) (h5 : terminalSmall.Predicate15 x) (h6 : terminalSmall.Predicate16 x) (h7 : terminalSmall.Predicate17 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate20 x) (h10 : terminalSmall.Predicate34 x) (h11 : terminalSmall.Predicate4 x) (h12 : terminalSmall.Predicate5 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate1351 x) (h15 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskian.Predicate22 at h0
  unfold flatWronskianNative6412.Predicate13 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate14 at h4
  unfold terminalSmall.Predicate15 at h5
  unfold terminalSmall.Predicate16 at h6
  unfold terminalSmall.Predicate17 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate20 at h9
  unfold terminalSmall.Predicate34 at h10
  unfold terminalSmall.Predicate4 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate1351 at h14
  unfold terminalTransportLoss.Predicate28 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut42 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate22 x) (h1 : flatWronskianNative6412.Predicate18 x) (h2 : terminalLog.Predicate20 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate10 x) (h5 : terminalSmall.Predicate11 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate14 x) (h8 : terminalSmall.Predicate15 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate2 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate34 x) (h13 : terminalSmall.Predicate4 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate17 x) : False := by
  unfold flatWronskian.Predicate22 at h0
  unfold flatWronskianNative6412.Predicate18 at h1
  unfold terminalLog.Predicate20 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate10 at h4
  unfold terminalSmall.Predicate11 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate14 at h7
  unfold terminalSmall.Predicate15 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate2 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate34 at h12
  unfold terminalSmall.Predicate4 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate17 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut43 (x : ℕ→ℚ) (h0 : HighCost1 x) (h1 : flatWronskian.Predicate19 x) (h2 : flatWronskianNative6412.Predicate13 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate10 x) (h5 : terminalSmall.Predicate11 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate14 x) (h8 : terminalSmall.Predicate15 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate2 x) (h11 : terminalSmall.Predicate20 x) (h12 : terminalSmall.Predicate34 x) (h13 : terminalSmall.Predicate4 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate8 x) (h16 : terminalSmall.Predicate9 x) : False := by
  unfold HighCost1 at h0
  unfold flatWronskian.Predicate19 at h1
  unfold flatWronskianNative6412.Predicate13 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate10 at h4
  unfold terminalSmall.Predicate11 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate14 at h7
  unfold terminalSmall.Predicate15 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate2 at h10
  unfold terminalSmall.Predicate20 at h11
  unfold terminalSmall.Predicate34 at h12
  unfold terminalSmall.Predicate4 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate8 at h15
  unfold terminalSmall.Predicate9 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut44 (x : ℕ→ℚ) (h0 : HighCost1 x) (h1 : flatWronskian.Predicate22 x) (h2 : flatWronskianNative6412.Predicate18 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate10 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate17 x) (h10 : terminalSmall.Predicate2 x) (h11 : terminalSmall.Predicate20 x) (h12 : terminalSmall.Predicate34 x) (h13 : terminalSmall.Predicate4 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold HighCost1 at h0
  unfold flatWronskian.Predicate22 at h1
  unfold flatWronskianNative6412.Predicate18 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate10 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate17 at h9
  unfold terminalSmall.Predicate2 at h10
  unfold terminalSmall.Predicate20 at h11
  unfold terminalSmall.Predicate34 at h12
  unfold terminalSmall.Predicate4 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut45 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate19 x) (h1 : flatWronskianNative6412.Predicate13 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate14 x) (h6 : terminalSmall.Predicate15 x) (h7 : terminalSmall.Predicate17 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate21 x) (h10 : terminalSmall.Predicate4 x) (h11 : terminalSmall.Predicate5 x) (h12 : terminalSmall.Predicate8 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskian.Predicate19 at h0
  unfold flatWronskianNative6412.Predicate13 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate14 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate17 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate21 at h9
  unfold terminalSmall.Predicate4 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate8 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate28 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem r3cut46 (x : ℕ→ℚ) (h0 : HighCost1 x) (h1 : flatWronskian.Predicate19 x) (h2 : flatWronskianNative6412.Predicate18 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate10 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate17 x) (h10 : terminalSmall.Predicate2 x) (h11 : terminalSmall.Predicate21 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate28 x) : False := by
  unfold HighCost1 at h0
  unfold flatWronskian.Predicate19 at h1
  unfold flatWronskianNative6412.Predicate18 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate10 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate17 at h9
  unfold terminalSmall.Predicate2 at h10
  unfold terminalSmall.Predicate21 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate28 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut47 (x : ℕ→ℚ) (h0 : Aux106 x) (h1 : HighCost0 x) (h2 : HighCost1 x) (h3 : flatWronskianNative6412.Predicate19 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate17 x) (h10 : terminalSmall.Predicate20 x) (h11 : terminalSmall.Predicate21 x) (h12 : terminalSmall.Predicate3 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold HighCost0 at h1
  unfold HighCost1 at h2
  unfold flatWronskianNative6412.Predicate19 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate17 at h9
  unfold terminalSmall.Predicate20 at h10
  unfold terminalSmall.Predicate21 at h11
  unfold terminalSmall.Predicate3 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut48 (x : ℕ→ℚ) (h0 : Aux106 x) (h1 : HighCost0 x) (h2 : HighCost1 x) (h3 : flatWronskianNative6412.Predicate20 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate11 x) (h6 : terminalSmall.Predicate12 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate20 x) (h10 : terminalSmall.Predicate21 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold HighCost0 at h1
  unfold HighCost1 at h2
  unfold flatWronskianNative6412.Predicate20 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate11 at h5
  unfold terminalSmall.Predicate12 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate20 at h9
  unfold terminalSmall.Predicate21 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut49 (x : ℕ→ℚ) (h0 : Aux106 x) (h1 : HighCost0 x) (h2 : HighCost1 x) (h3 : flatWronskianNative6412.Predicate21 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate11 x) (h6 : terminalSmall.Predicate12 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate20 x) (h10 : terminalSmall.Predicate21 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold HighCost0 at h1
  unfold HighCost1 at h2
  unfold flatWronskianNative6412.Predicate21 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate11 at h5
  unfold terminalSmall.Predicate12 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate20 at h9
  unfold terminalSmall.Predicate21 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut50 (x : ℕ→ℚ) (h0 : Aux106 x) (h1 : HighCost0 x) (h2 : HighCost1 x) (h3 : flatWronskianNative6412.Predicate22 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate11 x) (h6 : terminalSmall.Predicate12 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate20 x) (h10 : terminalSmall.Predicate21 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold HighCost0 at h1
  unfold HighCost1 at h2
  unfold flatWronskianNative6412.Predicate22 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate11 at h5
  unfold terminalSmall.Predicate12 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate20 at h9
  unfold terminalSmall.Predicate21 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut51 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate13 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate14 x) (h5 : terminalSmall.Predicate15 x) (h6 : terminalSmall.Predicate17 x) (h7 : terminalSmall.Predicate2 x) (h8 : terminalSmall.Predicate21 x) (h9 : terminalSmall.Predicate26 x) (h10 : terminalSmall.Predicate4 x) (h11 : terminalSmall.Predicate5 x) (h12 : terminalSmall.Predicate8 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate13 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate14 at h4
  unfold terminalSmall.Predicate15 at h5
  unfold terminalSmall.Predicate17 at h6
  unfold terminalSmall.Predicate2 at h7
  unfold terminalSmall.Predicate21 at h8
  unfold terminalSmall.Predicate26 at h9
  unfold terminalSmall.Predicate4 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate8 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate28 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem r3cut52 (x : ℕ→ℚ) (h0 : HighCost1 x) (h1 : flatWronskianNative6412.Predicate18 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate14 x) (h6 : terminalSmall.Predicate15 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate17 x) (h9 : terminalSmall.Predicate2 x) (h10 : terminalSmall.Predicate21 x) (h11 : terminalSmall.Predicate26 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate28 x) : False := by
  unfold HighCost1 at h0
  unfold flatWronskianNative6412.Predicate18 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate14 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate17 at h8
  unfold terminalSmall.Predicate2 at h9
  unfold terminalSmall.Predicate21 at h10
  unfold terminalSmall.Predicate26 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate28 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut53 (x : ℕ→ℚ) (h0 : HighCost0 x) (h1 : flatWronskian.Predicate20 x) (h2 : flatWronskianNative6412.Predicate13 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate17 x) (h9 : terminalSmall.Predicate2 x) (h10 : terminalSmall.Predicate20 x) (h11 : terminalSmall.Predicate35 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate8 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate28 x) : False := by
  unfold HighCost0 at h0
  unfold flatWronskian.Predicate20 at h1
  unfold flatWronskianNative6412.Predicate13 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate17 at h8
  unfold terminalSmall.Predicate2 at h9
  unfold terminalSmall.Predicate20 at h10
  unfold terminalSmall.Predicate35 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate8 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate28 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut54 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate20 x) (h1 : flatWronskianNative6412.Predicate18 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate16 x) (h7 : terminalSmall.Predicate2 x) (h8 : terminalSmall.Predicate20 x) (h9 : terminalSmall.Predicate21 x) (h10 : terminalSmall.Predicate33 x) (h11 : terminalSmall.Predicate35 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold flatWronskian.Predicate20 at h0
  unfold flatWronskianNative6412.Predicate18 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate16 at h6
  unfold terminalSmall.Predicate2 at h7
  unfold terminalSmall.Predicate20 at h8
  unfold terminalSmall.Predicate21 at h9
  unfold terminalSmall.Predicate33 at h10
  unfold terminalSmall.Predicate35 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut55 (x : ℕ→ℚ) (h0 : HighCost0 x) (h1 : flatWronskianNative6412.Predicate13 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate12 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate14 x) (h6 : terminalSmall.Predicate16 x) (h7 : terminalSmall.Predicate17 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate20 x) (h10 : terminalSmall.Predicate27 x) (h11 : terminalSmall.Predicate35 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate8 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate28 x) : False := by
  unfold HighCost0 at h0
  unfold flatWronskianNative6412.Predicate13 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate12 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate14 at h5
  unfold terminalSmall.Predicate16 at h6
  unfold terminalSmall.Predicate17 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate20 at h9
  unfold terminalSmall.Predicate27 at h10
  unfold terminalSmall.Predicate35 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate8 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate28 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut56 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate18 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate11 x) (h3 : terminalSmall.Predicate12 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate16 x) (h6 : terminalSmall.Predicate2 x) (h7 : terminalSmall.Predicate20 x) (h8 : terminalSmall.Predicate21 x) (h9 : terminalSmall.Predicate27 x) (h10 : terminalSmall.Predicate33 x) (h11 : terminalSmall.Predicate35 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold flatWronskianNative6412.Predicate18 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate11 at h2
  unfold terminalSmall.Predicate12 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate16 at h5
  unfold terminalSmall.Predicate2 at h6
  unfold terminalSmall.Predicate20 at h7
  unfold terminalSmall.Predicate21 at h8
  unfold terminalSmall.Predicate27 at h9
  unfold terminalSmall.Predicate33 at h10
  unfold terminalSmall.Predicate35 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut57 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate21 x) (h1 : flatWronskianNative6412.Predicate13 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate15 x) (h5 : terminalSmall.Predicate16 x) (h6 : terminalSmall.Predicate17 x) (h7 : terminalSmall.Predicate2 x) (h8 : terminalSmall.Predicate20 x) (h9 : terminalSmall.Predicate21 x) (h10 : terminalSmall.Predicate35 x) (h11 : terminalSmall.Predicate4 x) (h12 : terminalSmall.Predicate5 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold flatWronskian.Predicate21 at h0
  unfold flatWronskianNative6412.Predicate13 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate15 at h4
  unfold terminalSmall.Predicate16 at h5
  unfold terminalSmall.Predicate17 at h6
  unfold terminalSmall.Predicate2 at h7
  unfold terminalSmall.Predicate20 at h8
  unfold terminalSmall.Predicate21 at h9
  unfold terminalSmall.Predicate35 at h10
  unfold terminalSmall.Predicate4 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate1352 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem r3cut58 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate21 x) (h1 : flatWronskianNative6412.Predicate18 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate16 x) (h7 : terminalSmall.Predicate2 x) (h8 : terminalSmall.Predicate20 x) (h9 : terminalSmall.Predicate21 x) (h10 : terminalSmall.Predicate33 x) (h11 : terminalSmall.Predicate35 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold flatWronskian.Predicate21 at h0
  unfold flatWronskianNative6412.Predicate18 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate16 at h6
  unfold terminalSmall.Predicate2 at h7
  unfold terminalSmall.Predicate20 at h8
  unfold terminalSmall.Predicate21 at h9
  unfold terminalSmall.Predicate33 at h10
  unfold terminalSmall.Predicate35 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut59 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate22 x) (h1 : flatWronskianNative6412.Predicate13 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate16 x) (h7 : terminalSmall.Predicate2 x) (h8 : terminalSmall.Predicate20 x) (h9 : terminalSmall.Predicate21 x) (h10 : terminalSmall.Predicate33 x) (h11 : terminalSmall.Predicate35 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold flatWronskian.Predicate22 at h0
  unfold flatWronskianNative6412.Predicate13 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate16 at h6
  unfold terminalSmall.Predicate2 at h7
  unfold terminalSmall.Predicate20 at h8
  unfold terminalSmall.Predicate21 at h9
  unfold terminalSmall.Predicate33 at h10
  unfold terminalSmall.Predicate35 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut60 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate18 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate11 x) (h3 : terminalSmall.Predicate12 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate16 x) (h6 : terminalSmall.Predicate2 x) (h7 : terminalSmall.Predicate20 x) (h8 : terminalSmall.Predicate21 x) (h9 : terminalSmall.Predicate28 x) (h10 : terminalSmall.Predicate33 x) (h11 : terminalSmall.Predicate35 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold flatWronskianNative6412.Predicate18 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate11 at h2
  unfold terminalSmall.Predicate12 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate16 at h5
  unfold terminalSmall.Predicate2 at h6
  unfold terminalSmall.Predicate20 at h7
  unfold terminalSmall.Predicate21 at h8
  unfold terminalSmall.Predicate28 at h9
  unfold terminalSmall.Predicate33 at h10
  unfold terminalSmall.Predicate35 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut61 (x : ℕ→ℚ) (h0 : HighCost0 x) (h1 : flatWronskian.Predicate22 x) (h2 : flatWronskianNative6412.Predicate18 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate16 x) (h7 : terminalSmall.Predicate2 x) (h8 : terminalSmall.Predicate20 x) (h9 : terminalSmall.Predicate21 x) (h10 : terminalSmall.Predicate33 x) (h11 : terminalSmall.Predicate35 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate6 x) (h15 : terminalSmall.Predicate7 x) (h16 : terminalSmall.Predicate9 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold HighCost0 at h0
  unfold flatWronskian.Predicate22 at h1
  unfold flatWronskianNative6412.Predicate18 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate16 at h6
  unfold terminalSmall.Predicate2 at h7
  unfold terminalSmall.Predicate20 at h8
  unfold terminalSmall.Predicate21 at h9
  unfold terminalSmall.Predicate33 at h10
  unfold terminalSmall.Predicate35 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate6 at h14
  unfold terminalSmall.Predicate7 at h15
  unfold terminalSmall.Predicate9 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut62 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate19 x) (h1 : flatWronskianNative6412.Predicate13 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate17 x) (h9 : terminalSmall.Predicate2 x) (h10 : terminalSmall.Predicate20 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) (h16 : terminalTransportLoss.Predicate17 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskian.Predicate19 at h0
  unfold flatWronskianNative6412.Predicate13 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate17 at h8
  unfold terminalSmall.Predicate2 at h9
  unfold terminalSmall.Predicate20 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  unfold terminalTransportLoss.Predicate17 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut63 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate19 x) (h1 : flatWronskianNative6412.Predicate18 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate12 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate14 x) (h6 : terminalSmall.Predicate16 x) (h7 : terminalSmall.Predicate17 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate20 x) (h10 : terminalSmall.Predicate22 x) (h11 : terminalSmall.Predicate35 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) (h16 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskian.Predicate19 at h0
  unfold flatWronskianNative6412.Predicate18 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate12 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate14 at h5
  unfold terminalSmall.Predicate16 at h6
  unfold terminalSmall.Predicate17 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate20 at h9
  unfold terminalSmall.Predicate22 at h10
  unfold terminalSmall.Predicate35 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  unfold terminalTransportLoss.Predicate28 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut64 (x : ℕ→ℚ) (h0 : Aux106 x) (h1 : HighCost0 x) (h2 : HighCost1 x) (h3 : flatWronskianNative6412.Predicate19 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate12 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate14 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate17 x) (h10 : terminalSmall.Predicate20 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold HighCost0 at h1
  unfold HighCost1 at h2
  unfold flatWronskianNative6412.Predicate19 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate12 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate14 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate17 at h9
  unfold terminalSmall.Predicate20 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut65 (x : ℕ→ℚ) (h0 : Aux106 x) (h1 : HighCost0 x) (h2 : HighCost1 x) (h3 : flatWronskianNative6412.Predicate20 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate12 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate14 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate17 x) (h10 : terminalSmall.Predicate20 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold HighCost0 at h1
  unfold HighCost1 at h2
  unfold flatWronskianNative6412.Predicate20 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate12 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate14 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate17 at h9
  unfold terminalSmall.Predicate20 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut66 (x : ℕ→ℚ) (h0 : Aux106 x) (h1 : HighCost0 x) (h2 : HighCost1 x) (h3 : flatWronskianNative6412.Predicate21 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate12 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate14 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate17 x) (h10 : terminalSmall.Predicate20 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold HighCost0 at h1
  unfold HighCost1 at h2
  unfold flatWronskianNative6412.Predicate21 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate12 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate14 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate17 at h9
  unfold terminalSmall.Predicate20 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut67 (x : ℕ→ℚ) (h0 : Aux106 x) (h1 : HighCost0 x) (h2 : HighCost1 x) (h3 : flatWronskianNative6412.Predicate22 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate12 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate14 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate17 x) (h10 : terminalSmall.Predicate20 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold HighCost0 at h1
  unfold HighCost1 at h2
  unfold flatWronskianNative6412.Predicate22 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate12 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate14 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate17 at h9
  unfold terminalSmall.Predicate20 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut68 (x : ℕ→ℚ) (h0 : HighCost1 x) (h1 : flatWronskian.Predicate20 x) (h2 : flatWronskianNative6412.Predicate18 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate17 x) (h9 : terminalSmall.Predicate2 x) (h10 : terminalSmall.Predicate20 x) (h11 : terminalSmall.Predicate35 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate8 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1351 x) : False := by
  unfold HighCost1 at h0
  unfold flatWronskian.Predicate20 at h1
  unfold flatWronskianNative6412.Predicate18 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate17 at h8
  unfold terminalSmall.Predicate2 at h9
  unfold terminalSmall.Predicate20 at h10
  unfold terminalSmall.Predicate35 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate8 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1351 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut69 (x : ℕ→ℚ) (h0 : HighCost0 x) (h1 : HighCost1 x) (h2 : flatWronskianNative6412.Predicate13 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate12 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate14 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate2 x) (h10 : terminalSmall.Predicate20 x) (h11 : terminalSmall.Predicate22 x) (h12 : terminalSmall.Predicate26 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate4 x) (h15 : terminalSmall.Predicate5 x) (h16 : terminalSmall.Predicate9 x) : False := by
  unfold HighCost0 at h0
  unfold HighCost1 at h1
  unfold flatWronskianNative6412.Predicate13 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate12 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate14 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate2 at h9
  unfold terminalSmall.Predicate20 at h10
  unfold terminalSmall.Predicate22 at h11
  unfold terminalSmall.Predicate26 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate4 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate9 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut70 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate18 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate12 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate14 x) (h6 : terminalSmall.Predicate15 x) (h7 : terminalSmall.Predicate17 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate20 x) (h10 : terminalSmall.Predicate26 x) (h11 : terminalSmall.Predicate4 x) (h12 : terminalSmall.Predicate5 x) (h13 : terminalSmall.Predicate8 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) (h16 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate18 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate12 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate14 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate17 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate20 at h9
  unfold terminalSmall.Predicate26 at h10
  unfold terminalSmall.Predicate4 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate8 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  unfold terminalTransportLoss.Predicate28 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut71 (x : ℕ→ℚ) (h0 : HighCost1 x) (h1 : flatWronskianNative6412.Predicate18 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate12 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate14 x) (h6 : terminalSmall.Predicate16 x) (h7 : terminalSmall.Predicate17 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate20 x) (h10 : terminalSmall.Predicate27 x) (h11 : terminalSmall.Predicate35 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate8 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1351 x) : False := by
  unfold HighCost1 at h0
  unfold flatWronskianNative6412.Predicate18 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate12 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate14 at h5
  unfold terminalSmall.Predicate16 at h6
  unfold terminalSmall.Predicate17 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate20 at h9
  unfold terminalSmall.Predicate27 at h10
  unfold terminalSmall.Predicate35 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate8 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1351 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut72 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate21 x) (h1 : flatWronskianNative6412.Predicate13 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate17 x) (h9 : terminalSmall.Predicate2 x) (h10 : terminalSmall.Predicate20 x) (h11 : terminalSmall.Predicate4 x) (h12 : terminalSmall.Predicate5 x) (h13 : terminalSmall.Predicate8 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) (h16 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskian.Predicate21 at h0
  unfold flatWronskianNative6412.Predicate13 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate17 at h8
  unfold terminalSmall.Predicate2 at h9
  unfold terminalSmall.Predicate20 at h10
  unfold terminalSmall.Predicate4 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate8 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  unfold terminalTransportLoss.Predicate28 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut73 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate21 x) (h1 : flatWronskianNative6412.Predicate18 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate12 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate14 x) (h6 : terminalSmall.Predicate16 x) (h7 : terminalSmall.Predicate17 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate20 x) (h10 : terminalSmall.Predicate35 x) (h11 : terminalSmall.Predicate4 x) (h12 : terminalSmall.Predicate5 x) (h13 : terminalSmall.Predicate8 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1351 x) (h16 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskian.Predicate21 at h0
  unfold flatWronskianNative6412.Predicate18 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate12 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate14 at h5
  unfold terminalSmall.Predicate16 at h6
  unfold terminalSmall.Predicate17 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate20 at h9
  unfold terminalSmall.Predicate35 at h10
  unfold terminalSmall.Predicate4 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate8 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1351 at h15
  unfold terminalTransportLoss.Predicate28 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut74 (x : ℕ→ℚ) (h0 : HighCost0 x) (h1 : HighCost1 x) (h2 : flatWronskianNative6412.Predicate13 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate17 x) (h9 : terminalSmall.Predicate2 x) (h10 : terminalSmall.Predicate20 x) (h11 : terminalSmall.Predicate28 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate4 x) (h15 : terminalSmall.Predicate5 x) (h16 : terminalSmall.Predicate9 x) : False := by
  unfold HighCost0 at h0
  unfold HighCost1 at h1
  unfold flatWronskianNative6412.Predicate13 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate17 at h8
  unfold terminalSmall.Predicate2 at h9
  unfold terminalSmall.Predicate20 at h10
  unfold terminalSmall.Predicate28 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate4 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate9 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut75 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate18 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate12 x) (h3 : terminalSmall.Predicate13 x) (h4 : terminalSmall.Predicate14 x) (h5 : terminalSmall.Predicate16 x) (h6 : terminalSmall.Predicate17 x) (h7 : terminalSmall.Predicate2 x) (h8 : terminalSmall.Predicate20 x) (h9 : terminalSmall.Predicate28 x) (h10 : terminalSmall.Predicate35 x) (h11 : terminalSmall.Predicate4 x) (h12 : terminalSmall.Predicate5 x) (h13 : terminalSmall.Predicate8 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1351 x) (h16 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate18 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate12 at h2
  unfold terminalSmall.Predicate13 at h3
  unfold terminalSmall.Predicate14 at h4
  unfold terminalSmall.Predicate16 at h5
  unfold terminalSmall.Predicate17 at h6
  unfold terminalSmall.Predicate2 at h7
  unfold terminalSmall.Predicate20 at h8
  unfold terminalSmall.Predicate28 at h9
  unfold terminalSmall.Predicate35 at h10
  unfold terminalSmall.Predicate4 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate8 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1351 at h15
  unfold terminalTransportLoss.Predicate28 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut76 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate22 x) (h1 : flatWronskianNative6412.Predicate13 x) (h2 : terminalLog.Predicate20 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate10 x) (h5 : terminalSmall.Predicate11 x) (h6 : terminalSmall.Predicate12 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate14 x) (h9 : terminalSmall.Predicate15 x) (h10 : terminalSmall.Predicate16 x) (h11 : terminalSmall.Predicate17 x) (h12 : terminalSmall.Predicate2 x) (h13 : terminalSmall.Predicate20 x) (h14 : terminalSmall.Predicate33 x) (h15 : terminalSmall.Predicate35 x) (h16 : terminalSmall.Predicate4 x) (h17 : terminalSmall.Predicate5 x) (h18 : terminalSmall.Predicate8 x) (h19 : terminalSmall.Predicate9 x) (h20 : terminalTransportLoss.Predicate1351 x) (h21 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskian.Predicate22 at h0
  unfold flatWronskianNative6412.Predicate13 at h1
  unfold terminalLog.Predicate20 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate10 at h4
  unfold terminalSmall.Predicate11 at h5
  unfold terminalSmall.Predicate12 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate15 at h9
  unfold terminalSmall.Predicate16 at h10
  unfold terminalSmall.Predicate17 at h11
  unfold terminalSmall.Predicate2 at h12
  unfold terminalSmall.Predicate20 at h13
  unfold terminalSmall.Predicate33 at h14
  unfold terminalSmall.Predicate35 at h15
  unfold terminalSmall.Predicate4 at h16
  unfold terminalSmall.Predicate5 at h17
  unfold terminalSmall.Predicate8 at h18
  unfold terminalSmall.Predicate9 at h19
  unfold terminalTransportLoss.Predicate1351 at h20
  unfold terminalTransportLoss.Predicate28 at h21
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21]
private theorem r3cut77 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate22 x) (h1 : flatWronskianNative6412.Predicate18 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate12 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate14 x) (h6 : terminalSmall.Predicate16 x) (h7 : terminalSmall.Predicate17 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate20 x) (h10 : terminalSmall.Predicate35 x) (h11 : terminalSmall.Predicate4 x) (h12 : terminalSmall.Predicate5 x) (h13 : terminalSmall.Predicate8 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1351 x) (h16 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskian.Predicate22 at h0
  unfold flatWronskianNative6412.Predicate18 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate12 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate14 at h5
  unfold terminalSmall.Predicate16 at h6
  unfold terminalSmall.Predicate17 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate20 at h9
  unfold terminalSmall.Predicate35 at h10
  unfold terminalSmall.Predicate4 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate8 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1351 at h15
  unfold terminalTransportLoss.Predicate28 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut78 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate22 x) (h1 : flatWronskianNative6412.Predicate13 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate20 x) (h10 : terminalSmall.Predicate22 x) (h11 : terminalSmall.Predicate35 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) (h16 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskian.Predicate22 at h0
  unfold flatWronskianNative6412.Predicate13 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate20 at h9
  unfold terminalSmall.Predicate22 at h10
  unfold terminalSmall.Predicate35 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  unfold terminalTransportLoss.Predicate28 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut79 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate18 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate12 x) (h3 : terminalSmall.Predicate13 x) (h4 : terminalSmall.Predicate14 x) (h5 : terminalSmall.Predicate16 x) (h6 : terminalSmall.Predicate17 x) (h7 : terminalSmall.Predicate2 x) (h8 : terminalSmall.Predicate20 x) (h9 : terminalSmall.Predicate29 x) (h10 : terminalSmall.Predicate35 x) (h11 : terminalSmall.Predicate4 x) (h12 : terminalSmall.Predicate5 x) (h13 : terminalSmall.Predicate8 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) (h16 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate18 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate12 at h2
  unfold terminalSmall.Predicate13 at h3
  unfold terminalSmall.Predicate14 at h4
  unfold terminalSmall.Predicate16 at h5
  unfold terminalSmall.Predicate17 at h6
  unfold terminalSmall.Predicate2 at h7
  unfold terminalSmall.Predicate20 at h8
  unfold terminalSmall.Predicate29 at h9
  unfold terminalSmall.Predicate35 at h10
  unfold terminalSmall.Predicate4 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate8 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  unfold terminalTransportLoss.Predicate28 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut80 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate22 x) (h1 : flatWronskianNative6412.Predicate13 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate20 x) (h10 : terminalSmall.Predicate35 x) (h11 : terminalSmall.Predicate4 x) (h12 : terminalSmall.Predicate5 x) (h13 : terminalSmall.Predicate8 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskian.Predicate22 at h0
  unfold flatWronskianNative6412.Predicate13 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate20 at h9
  unfold terminalSmall.Predicate35 at h10
  unfold terminalSmall.Predicate4 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate8 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate28 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut81 (x : ℕ→ℚ) (h0 : Aux106 x) (h1 : HighCost0 x) (h2 : HighCost1 x) (h3 : flatWronskianNative6412.Predicate19 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate14 x) (h9 : terminalSmall.Predicate15 x) (h10 : terminalSmall.Predicate16 x) (h11 : terminalSmall.Predicate24 x) (h12 : terminalSmall.Predicate3 x) (h13 : terminalSmall.Predicate33 x) (h14 : terminalSmall.Predicate34 x) (h15 : terminalSmall.Predicate5 x) (h16 : terminalSmall.Predicate9 x) (h17 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold HighCost0 at h1
  unfold HighCost1 at h2
  unfold flatWronskianNative6412.Predicate19 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate15 at h9
  unfold terminalSmall.Predicate16 at h10
  unfold terminalSmall.Predicate24 at h11
  unfold terminalSmall.Predicate3 at h12
  unfold terminalSmall.Predicate33 at h13
  unfold terminalSmall.Predicate34 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate9 at h16
  unfold terminalTransportLoss.Predicate1352 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut82 (x : ℕ→ℚ) (h0 : Aux106 x) (h1 : HighCost0 x) (h2 : HighCost1 x) (h3 : flatWronskianNative6412.Predicate20 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate14 x) (h9 : terminalSmall.Predicate15 x) (h10 : terminalSmall.Predicate16 x) (h11 : terminalSmall.Predicate24 x) (h12 : terminalSmall.Predicate3 x) (h13 : terminalSmall.Predicate33 x) (h14 : terminalSmall.Predicate34 x) (h15 : terminalSmall.Predicate5 x) (h16 : terminalSmall.Predicate9 x) (h17 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold HighCost0 at h1
  unfold HighCost1 at h2
  unfold flatWronskianNative6412.Predicate20 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate15 at h9
  unfold terminalSmall.Predicate16 at h10
  unfold terminalSmall.Predicate24 at h11
  unfold terminalSmall.Predicate3 at h12
  unfold terminalSmall.Predicate33 at h13
  unfold terminalSmall.Predicate34 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate9 at h16
  unfold terminalTransportLoss.Predicate1352 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut83 (x : ℕ→ℚ) (h0 : Aux106 x) (h1 : HighCost0 x) (h2 : HighCost1 x) (h3 : flatWronskianNative6412.Predicate21 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate14 x) (h9 : terminalSmall.Predicate15 x) (h10 : terminalSmall.Predicate16 x) (h11 : terminalSmall.Predicate24 x) (h12 : terminalSmall.Predicate3 x) (h13 : terminalSmall.Predicate33 x) (h14 : terminalSmall.Predicate34 x) (h15 : terminalSmall.Predicate5 x) (h16 : terminalSmall.Predicate9 x) (h17 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold HighCost0 at h1
  unfold HighCost1 at h2
  unfold flatWronskianNative6412.Predicate21 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate15 at h9
  unfold terminalSmall.Predicate16 at h10
  unfold terminalSmall.Predicate24 at h11
  unfold terminalSmall.Predicate3 at h12
  unfold terminalSmall.Predicate33 at h13
  unfold terminalSmall.Predicate34 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate9 at h16
  unfold terminalTransportLoss.Predicate1352 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut84 (x : ℕ→ℚ) (h0 : Aux106 x) (h1 : HighCost0 x) (h2 : HighCost1 x) (h3 : flatWronskianNative6412.Predicate22 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate14 x) (h9 : terminalSmall.Predicate15 x) (h10 : terminalSmall.Predicate16 x) (h11 : terminalSmall.Predicate24 x) (h12 : terminalSmall.Predicate3 x) (h13 : terminalSmall.Predicate33 x) (h14 : terminalSmall.Predicate34 x) (h15 : terminalSmall.Predicate5 x) (h16 : terminalSmall.Predicate9 x) (h17 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold HighCost0 at h1
  unfold HighCost1 at h2
  unfold flatWronskianNative6412.Predicate22 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate15 at h9
  unfold terminalSmall.Predicate16 at h10
  unfold terminalSmall.Predicate24 at h11
  unfold terminalSmall.Predicate3 at h12
  unfold terminalSmall.Predicate33 at h13
  unfold terminalSmall.Predicate34 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate9 at h16
  unfold terminalTransportLoss.Predicate1352 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut85 (x : ℕ→ℚ) (h0 : HighCost1 x) (h1 : flatWronskian.Predicate21 x) (h2 : flatWronskianNative6412.Predicate13 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate10 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate17 x) (h10 : terminalSmall.Predicate2 x) (h11 : terminalSmall.Predicate24 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate8 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate28 x) : False := by
  unfold HighCost1 at h0
  unfold flatWronskian.Predicate21 at h1
  unfold flatWronskianNative6412.Predicate13 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate10 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate17 at h9
  unfold terminalSmall.Predicate2 at h10
  unfold terminalSmall.Predicate24 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate8 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate28 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut86 (x : ℕ→ℚ) (h0 : HighCost1 x) (h1 : flatWronskian.Predicate21 x) (h2 : flatWronskianNative6412.Predicate18 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate10 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate17 x) (h10 : terminalSmall.Predicate2 x) (h11 : terminalSmall.Predicate24 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate8 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate28 x) : False := by
  unfold HighCost1 at h0
  unfold flatWronskian.Predicate21 at h1
  unfold flatWronskianNative6412.Predicate18 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate10 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate17 at h9
  unfold terminalSmall.Predicate2 at h10
  unfold terminalSmall.Predicate24 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate8 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate28 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut87 (x : ℕ→ℚ) (h0 : HighCost0 x) (h1 : flatWronskian.Predicate22 x) (h2 : flatWronskianNative6412.Predicate13 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate10 x) (h5 : terminalSmall.Predicate11 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate2 x) (h10 : terminalSmall.Predicate33 x) (h11 : terminalSmall.Predicate34 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1351 x) (h16 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold HighCost0 at h0
  unfold flatWronskian.Predicate22 at h1
  unfold flatWronskianNative6412.Predicate13 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate10 at h4
  unfold terminalSmall.Predicate11 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate2 at h9
  unfold terminalSmall.Predicate33 at h10
  unfold terminalSmall.Predicate34 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1351 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut88 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate18 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate2 x) (h10 : terminalSmall.Predicate24 x) (h11 : terminalSmall.Predicate28 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate34 x) (h14 : terminalSmall.Predicate4 x) (h15 : terminalSmall.Predicate5 x) (h16 : terminalSmall.Predicate9 x) (h17 : terminalTransportLoss.Predicate1351 x) : False := by
  unfold flatWronskianNative6412.Predicate18 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate2 at h9
  unfold terminalSmall.Predicate24 at h10
  unfold terminalSmall.Predicate28 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate34 at h13
  unfold terminalSmall.Predicate4 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate9 at h16
  unfold terminalTransportLoss.Predicate1351 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut89 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate22 x) (h1 : flatWronskianNative6412.Predicate18 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate14 x) (h6 : terminalSmall.Predicate15 x) (h7 : terminalSmall.Predicate17 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate4 x) (h11 : terminalSmall.Predicate5 x) (h12 : terminalSmall.Predicate8 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate1352 x) (h15 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskian.Predicate22 at h0
  unfold flatWronskianNative6412.Predicate18 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate14 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate17 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate4 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate8 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate1352 at h14
  unfold terminalTransportLoss.Predicate28 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut90 (x : ℕ→ℚ) (h0 : Aux106 x) (h1 : HighCost0 x) (h2 : HighCost1 x) (h3 : flatWronskianNative6412.Predicate19 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate14 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate17 x) (h11 : terminalSmall.Predicate24 x) (h12 : terminalSmall.Predicate3 x) (h13 : terminalSmall.Predicate33 x) (h14 : terminalSmall.Predicate35 x) (h15 : terminalSmall.Predicate5 x) (h16 : terminalSmall.Predicate9 x) (h17 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold HighCost0 at h1
  unfold HighCost1 at h2
  unfold flatWronskianNative6412.Predicate19 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate17 at h10
  unfold terminalSmall.Predicate24 at h11
  unfold terminalSmall.Predicate3 at h12
  unfold terminalSmall.Predicate33 at h13
  unfold terminalSmall.Predicate35 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate9 at h16
  unfold terminalTransportLoss.Predicate1352 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut91 (x : ℕ→ℚ) (h0 : Aux106 x) (h1 : HighCost0 x) (h2 : HighCost1 x) (h3 : flatWronskianNative6412.Predicate20 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate14 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate21 x) (h11 : terminalSmall.Predicate24 x) (h12 : terminalSmall.Predicate3 x) (h13 : terminalSmall.Predicate33 x) (h14 : terminalSmall.Predicate35 x) (h15 : terminalSmall.Predicate5 x) (h16 : terminalSmall.Predicate9 x) (h17 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold HighCost0 at h1
  unfold HighCost1 at h2
  unfold flatWronskianNative6412.Predicate20 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate21 at h10
  unfold terminalSmall.Predicate24 at h11
  unfold terminalSmall.Predicate3 at h12
  unfold terminalSmall.Predicate33 at h13
  unfold terminalSmall.Predicate35 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate9 at h16
  unfold terminalTransportLoss.Predicate1352 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut92 (x : ℕ→ℚ) (h0 : Aux106 x) (h1 : HighCost0 x) (h2 : HighCost1 x) (h3 : flatWronskianNative6412.Predicate21 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate14 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate21 x) (h11 : terminalSmall.Predicate24 x) (h12 : terminalSmall.Predicate3 x) (h13 : terminalSmall.Predicate33 x) (h14 : terminalSmall.Predicate35 x) (h15 : terminalSmall.Predicate5 x) (h16 : terminalSmall.Predicate9 x) (h17 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold HighCost0 at h1
  unfold HighCost1 at h2
  unfold flatWronskianNative6412.Predicate21 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate21 at h10
  unfold terminalSmall.Predicate24 at h11
  unfold terminalSmall.Predicate3 at h12
  unfold terminalSmall.Predicate33 at h13
  unfold terminalSmall.Predicate35 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate9 at h16
  unfold terminalTransportLoss.Predicate1352 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut93 (x : ℕ→ℚ) (h0 : Aux106 x) (h1 : HighCost0 x) (h2 : HighCost1 x) (h3 : flatWronskianNative6412.Predicate22 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate13 x) (h8 : terminalSmall.Predicate14 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate21 x) (h11 : terminalSmall.Predicate24 x) (h12 : terminalSmall.Predicate3 x) (h13 : terminalSmall.Predicate33 x) (h14 : terminalSmall.Predicate35 x) (h15 : terminalSmall.Predicate5 x) (h16 : terminalSmall.Predicate9 x) (h17 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold HighCost0 at h1
  unfold HighCost1 at h2
  unfold flatWronskianNative6412.Predicate22 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate21 at h10
  unfold terminalSmall.Predicate24 at h11
  unfold terminalSmall.Predicate3 at h12
  unfold terminalSmall.Predicate33 at h13
  unfold terminalSmall.Predicate35 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate9 at h16
  unfold terminalTransportLoss.Predicate1352 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut94 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate20 x) (h1 : flatWronskianNative6412.Predicate13 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate17 x) (h9 : terminalSmall.Predicate2 x) (h10 : terminalSmall.Predicate24 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate35 x) (h13 : terminalSmall.Predicate4 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskian.Predicate20 at h0
  unfold flatWronskianNative6412.Predicate13 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate17 at h8
  unfold terminalSmall.Predicate2 at h9
  unfold terminalSmall.Predicate24 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate35 at h12
  unfold terminalSmall.Predicate4 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut95 (x : ℕ→ℚ) (h0 : HighCost1 x) (h1 : flatWronskian.Predicate20 x) (h2 : flatWronskianNative6412.Predicate18 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate10 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate17 x) (h10 : terminalSmall.Predicate2 x) (h11 : terminalSmall.Predicate24 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate8 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate28 x) : False := by
  unfold HighCost1 at h0
  unfold flatWronskian.Predicate20 at h1
  unfold flatWronskianNative6412.Predicate18 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate10 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate17 at h9
  unfold terminalSmall.Predicate2 at h10
  unfold terminalSmall.Predicate24 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate8 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate28 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut96 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate13 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate14 x) (h6 : terminalSmall.Predicate16 x) (h7 : terminalSmall.Predicate17 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate27 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate35 x) (h13 : terminalSmall.Predicate4 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate13 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate14 at h5
  unfold terminalSmall.Predicate16 at h6
  unfold terminalSmall.Predicate17 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate27 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate35 at h12
  unfold terminalSmall.Predicate4 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut97 (x : ℕ→ℚ) (h0 : HighCost1 x) (h1 : flatWronskian.Predicate22 x) (h2 : flatWronskianNative6412.Predicate13 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate10 x) (h5 : terminalSmall.Predicate11 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate14 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate17 x) (h10 : terminalSmall.Predicate2 x) (h11 : terminalSmall.Predicate24 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate4 x) (h15 : terminalSmall.Predicate5 x) (h16 : terminalSmall.Predicate9 x) (h17 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold HighCost1 at h0
  unfold flatWronskian.Predicate22 at h1
  unfold flatWronskianNative6412.Predicate13 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate10 at h4
  unfold terminalSmall.Predicate11 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate14 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate17 at h9
  unfold terminalSmall.Predicate2 at h10
  unfold terminalSmall.Predicate24 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate4 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate9 at h16
  unfold terminalTransportLoss.Predicate1352 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut98 (x : ℕ→ℚ) (h0 : HighCost1 x) (h1 : flatWronskian.Predicate19 x) (h2 : flatWronskianNative6412.Predicate18 x) (h3 : terminalSmall.Predicate0 x) (h4 : terminalSmall.Predicate10 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate17 x) (h10 : terminalSmall.Predicate2 x) (h11 : terminalSmall.Predicate24 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate8 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate28 x) : False := by
  unfold HighCost1 at h0
  unfold flatWronskian.Predicate19 at h1
  unfold flatWronskianNative6412.Predicate18 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate10 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate17 at h9
  unfold terminalSmall.Predicate2 at h10
  unfold terminalSmall.Predicate24 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate8 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate28 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut99 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate19 x) (h1 : flatWronskianNative6412.Predicate13 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate14 x) (h6 : terminalSmall.Predicate15 x) (h7 : terminalSmall.Predicate17 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate4 x) (h11 : terminalSmall.Predicate5 x) (h12 : terminalSmall.Predicate8 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate1352 x) (h15 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskian.Predicate19 at h0
  unfold flatWronskianNative6412.Predicate13 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate14 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate17 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate4 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate8 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate1352 at h14
  unfold terminalTransportLoss.Predicate28 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut100 (x : ℕ→ℚ) (h0 : Aux106 x) (h1 : HighCost0 x) (h2 : HighCost1 x) (h3 : flatWronskianNative6412.Predicate20 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate12 x) (h8 : terminalSmall.Predicate13 x) (h9 : terminalSmall.Predicate14 x) (h10 : terminalSmall.Predicate16 x) (h11 : terminalSmall.Predicate24 x) (h12 : terminalSmall.Predicate3 x) (h13 : terminalSmall.Predicate33 x) (h14 : terminalSmall.Predicate35 x) (h15 : terminalSmall.Predicate5 x) (h16 : terminalSmall.Predicate9 x) (h17 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold HighCost0 at h1
  unfold HighCost1 at h2
  unfold flatWronskianNative6412.Predicate20 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate12 at h7
  unfold terminalSmall.Predicate13 at h8
  unfold terminalSmall.Predicate14 at h9
  unfold terminalSmall.Predicate16 at h10
  unfold terminalSmall.Predicate24 at h11
  unfold terminalSmall.Predicate3 at h12
  unfold terminalSmall.Predicate33 at h13
  unfold terminalSmall.Predicate35 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate9 at h16
  unfold terminalTransportLoss.Predicate1352 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut101 (x : ℕ→ℚ) (h0 : Aux106 x) (h1 : HighCost0 x) (h2 : HighCost1 x) (h3 : flatWronskianNative6412.Predicate21 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate12 x) (h8 : terminalSmall.Predicate13 x) (h9 : terminalSmall.Predicate14 x) (h10 : terminalSmall.Predicate16 x) (h11 : terminalSmall.Predicate24 x) (h12 : terminalSmall.Predicate3 x) (h13 : terminalSmall.Predicate33 x) (h14 : terminalSmall.Predicate35 x) (h15 : terminalSmall.Predicate5 x) (h16 : terminalSmall.Predicate9 x) (h17 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold HighCost0 at h1
  unfold HighCost1 at h2
  unfold flatWronskianNative6412.Predicate21 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate12 at h7
  unfold terminalSmall.Predicate13 at h8
  unfold terminalSmall.Predicate14 at h9
  unfold terminalSmall.Predicate16 at h10
  unfold terminalSmall.Predicate24 at h11
  unfold terminalSmall.Predicate3 at h12
  unfold terminalSmall.Predicate33 at h13
  unfold terminalSmall.Predicate35 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate9 at h16
  unfold terminalTransportLoss.Predicate1352 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut102 (x : ℕ→ℚ) (h0 : Aux106 x) (h1 : HighCost0 x) (h2 : HighCost1 x) (h3 : flatWronskianNative6412.Predicate22 x) (h4 : terminalSmall.Predicate0 x) (h5 : terminalSmall.Predicate10 x) (h6 : terminalSmall.Predicate11 x) (h7 : terminalSmall.Predicate12 x) (h8 : terminalSmall.Predicate13 x) (h9 : terminalSmall.Predicate14 x) (h10 : terminalSmall.Predicate16 x) (h11 : terminalSmall.Predicate24 x) (h12 : terminalSmall.Predicate3 x) (h13 : terminalSmall.Predicate33 x) (h14 : terminalSmall.Predicate35 x) (h15 : terminalSmall.Predicate5 x) (h16 : terminalSmall.Predicate9 x) (h17 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold HighCost0 at h1
  unfold HighCost1 at h2
  unfold flatWronskianNative6412.Predicate22 at h3
  unfold terminalSmall.Predicate0 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate12 at h7
  unfold terminalSmall.Predicate13 at h8
  unfold terminalSmall.Predicate14 at h9
  unfold terminalSmall.Predicate16 at h10
  unfold terminalSmall.Predicate24 at h11
  unfold terminalSmall.Predicate3 at h12
  unfold terminalSmall.Predicate33 at h13
  unfold terminalSmall.Predicate35 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate9 at h16
  unfold terminalTransportLoss.Predicate1352 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
theorem exclude (x : ℕ→ℚ) (z : TerminalComparisonRows x)
    (rd : terminalTransportLoss.Predicate17 x) (re : terminalTransportLoss.Predicate26 x)
    (rf : terminalTransportLoss.Predicate28 x) (rg : terminalTransportLoss.Predicate1350 x)
    (rh : terminalTransportLoss.Predicate1351 x) (ri : terminalTransportLoss.Predicate1352 x)
    (a100 : Aux100 x) (a101 : Aux101 x) (a106 : Aux106 x) (price : flatWronskianNative6412.PriceFailure x)  (extraHigh0 : HighCost0 x) (extraHigh1 : HighCost1 x) : False := by
  rcases z.first with a0|a0
  · rcases z.fourth with a1|a1|a1
    · rcases z.shifted with a2|a2
      · rcases z.polar with a3|a3
        · rcases z.second with a4|a4
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut21 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut22 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut23 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut24 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut21 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut22 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut23 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut24 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
        · rcases z.second with a4|a4
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut21 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut22 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut23 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut24 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut21 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut22 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut23 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut24 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
      · rcases z.polar with a3|a3
        · rcases z.second with a4|a4
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut25 x extraHigh1 a5 a7 a4 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a3 z.base4 z.base5 z.base9 rf
                · exact r3cut26 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut25 x extraHigh1 a5 a7 a4 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a3 z.base4 z.base5 z.base9 rf
                · exact r3cut26 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut25 x extraHigh1 a5 a7 a4 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a3 z.base4 z.base5 z.base9 rf
                · exact r3cut26 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut25 x extraHigh1 a5 a7 a4 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a3 z.base4 z.base5 z.base9 rf
                · exact r3cut26 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut33 x a7 a4 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut34 x a7 z.base0 z.base10 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut35 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut36 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut37 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut38 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut37 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut38 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut33 x a7 a4 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut34 x a7 z.base0 z.base10 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut35 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut36 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut39 x extraHigh1 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut40 x a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut41 x a5 a7 z.base0 z.base10 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base9 rh rf
                · exact r3cut42 x a5 a7 a4 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 ri rd
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut43 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9
                · exact r3cut26 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut35 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut26 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut39 x extraHigh1 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut26 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut43 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9
                · exact r3cut26 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut37 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut34 x a7 z.base0 z.base10 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut35 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut36 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut37 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut38 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut37 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut38 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut41 x a5 a7 z.base0 z.base10 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base9 rh rf
                · exact r3cut34 x a7 z.base0 z.base10 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut35 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut36 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut39 x extraHigh1 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut40 x a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut41 x a5 a7 z.base0 z.base10 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base9 rh rf
                · exact r3cut44 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
        · rcases z.second with a4|a4
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut45 x a5 a7 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 a1 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut46 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 z.base4 z.base5 z.base9 rf
                · exact r3cut47 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base13 z.base15 z.base16 z.base17 a0 a1 z.base3 a3 z.base5 z.base9 ri
                · exact r3cut48 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut49 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut50 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut45 x a5 a7 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 a1 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut46 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 z.base4 z.base5 z.base9 rf
                · exact r3cut47 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base13 z.base15 z.base16 z.base17 a0 a1 z.base3 a3 z.base5 z.base9 ri
                · exact r3cut48 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut49 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut50 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut45 x a5 a7 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 a1 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut46 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 z.base4 z.base5 z.base9 rf
                · exact r3cut47 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base13 z.base15 z.base16 z.base17 a0 a1 z.base3 a3 z.base5 z.base9 ri
                · exact r3cut48 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut49 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut50 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut45 x a5 a7 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 a1 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut46 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 z.base4 z.base5 z.base9 rf
                · exact r3cut47 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base13 z.base15 z.base16 z.base17 a0 a1 z.base3 a3 z.base5 z.base9 ri
                · exact r3cut48 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut49 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut50 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut51 x a7 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 a1 a6 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut52 x extraHigh1 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 a6 z.base4 z.base5 z.base9 rf
                · exact r3cut47 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base13 z.base15 z.base16 z.base17 a0 a1 z.base3 a3 z.base5 z.base9 ri
                · exact r3cut48 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut49 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut50 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut53 x extraHigh0 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut54 x a5 a7 z.base0 z.base11 z.base12 z.base13 z.base16 z.base2 a0 a1 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut47 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base13 z.base15 z.base16 z.base17 a0 a1 z.base3 a3 z.base5 z.base9 ri
                · exact r3cut48 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut49 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut50 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut53 x extraHigh0 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut54 x a5 a7 z.base0 z.base11 z.base12 z.base13 z.base16 z.base2 a0 a1 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut47 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base13 z.base15 z.base16 z.base17 a0 a1 z.base3 a3 z.base5 z.base9 ri
                · exact r3cut48 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut49 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut50 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut53 x extraHigh0 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut54 x a5 a7 z.base0 z.base11 z.base12 z.base13 z.base16 z.base2 a0 a1 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut47 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base13 z.base15 z.base16 z.base17 a0 a1 z.base3 a3 z.base5 z.base9 ri
                · exact r3cut48 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut49 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut50 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut51 x a7 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 a1 a6 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut52 x extraHigh1 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 a6 z.base4 z.base5 z.base9 rf
                · exact r3cut47 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base13 z.base15 z.base16 z.base17 a0 a1 z.base3 a3 z.base5 z.base9 ri
                · exact r3cut48 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut49 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut50 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut55 x extraHigh0 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut56 x a7 z.base0 z.base11 z.base12 z.base13 z.base16 z.base2 a0 a1 a6 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut47 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base13 z.base15 z.base16 z.base17 a0 a1 z.base3 a3 z.base5 z.base9 ri
                · exact r3cut48 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut49 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut50 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut57 x a5 a7 z.base0 z.base10 z.base15 z.base16 z.base17 z.base2 a0 a1 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut58 x a5 a7 z.base0 z.base11 z.base12 z.base13 z.base16 z.base2 a0 a1 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut47 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base13 z.base15 z.base16 z.base17 a0 a1 z.base3 a3 z.base5 z.base9 ri
                · exact r3cut48 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut49 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut50 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut57 x a5 a7 z.base0 z.base10 z.base15 z.base16 z.base17 z.base2 a0 a1 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut58 x a5 a7 z.base0 z.base11 z.base12 z.base13 z.base16 z.base2 a0 a1 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut47 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base13 z.base15 z.base16 z.base17 a0 a1 z.base3 a3 z.base5 z.base9 ri
                · exact r3cut48 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut49 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut50 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut51 x a7 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 a1 a6 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut52 x extraHigh1 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 a6 z.base4 z.base5 z.base9 rf
                · exact r3cut47 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base13 z.base15 z.base16 z.base17 a0 a1 z.base3 a3 z.base5 z.base9 ri
                · exact r3cut48 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut49 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut50 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut55 x extraHigh0 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut56 x a7 z.base0 z.base11 z.base12 z.base13 z.base16 z.base2 a0 a1 a6 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut47 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base13 z.base15 z.base16 z.base17 a0 a1 z.base3 a3 z.base5 z.base9 ri
                · exact r3cut48 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut49 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut50 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut59 x a5 a7 z.base0 z.base11 z.base12 z.base13 z.base16 z.base2 a0 a1 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut60 x a7 z.base0 z.base11 z.base12 z.base13 z.base16 z.base2 a0 a1 a6 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut47 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base13 z.base15 z.base16 z.base17 a0 a1 z.base3 a3 z.base5 z.base9 ri
                · exact r3cut48 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut49 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut50 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut59 x a5 a7 z.base0 z.base11 z.base12 z.base13 z.base16 z.base2 a0 a1 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut61 x extraHigh0 a5 a7 z.base11 z.base12 z.base13 z.base16 z.base2 a0 a1 a2 a3 z.base4 z.base5 z.base6 z.base7 z.base9 rf
                · exact r3cut47 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base13 z.base15 z.base16 z.base17 a0 a1 z.base3 a3 z.base5 z.base9 ri
                · exact r3cut48 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut49 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut50 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut45 x a5 a7 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 a1 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut46 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 z.base4 z.base5 z.base9 rf
                · exact r3cut47 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base13 z.base15 z.base16 z.base17 a0 a1 z.base3 a3 z.base5 z.base9 ri
                · exact r3cut48 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut49 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut50 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut45 x a5 a7 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 a1 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut46 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 z.base4 z.base5 z.base9 rf
                · exact r3cut47 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base13 z.base15 z.base16 z.base17 a0 a1 z.base3 a3 z.base5 z.base9 ri
                · exact r3cut48 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut49 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut50 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut45 x a5 a7 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 a1 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut46 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 z.base4 z.base5 z.base9 rf
                · exact r3cut47 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base13 z.base15 z.base16 z.base17 a0 a1 z.base3 a3 z.base5 z.base9 ri
                · exact r3cut48 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut49 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut50 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut45 x a5 a7 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 a1 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut46 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 z.base4 z.base5 z.base9 rf
                · exact r3cut47 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base13 z.base15 z.base16 z.base17 a0 a1 z.base3 a3 z.base5 z.base9 ri
                · exact r3cut48 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut49 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut50 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut51 x a7 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 a1 a6 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut52 x extraHigh1 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 a6 z.base4 z.base5 z.base9 rf
                · exact r3cut47 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base13 z.base15 z.base16 z.base17 a0 a1 z.base3 a3 z.base5 z.base9 ri
                · exact r3cut48 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut49 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut50 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut53 x extraHigh0 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut54 x a5 a7 z.base0 z.base11 z.base12 z.base13 z.base16 z.base2 a0 a1 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut47 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base13 z.base15 z.base16 z.base17 a0 a1 z.base3 a3 z.base5 z.base9 ri
                · exact r3cut48 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut49 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut50 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut53 x extraHigh0 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut54 x a5 a7 z.base0 z.base11 z.base12 z.base13 z.base16 z.base2 a0 a1 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut47 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base13 z.base15 z.base16 z.base17 a0 a1 z.base3 a3 z.base5 z.base9 ri
                · exact r3cut48 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut49 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut50 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut53 x extraHigh0 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut54 x a5 a7 z.base0 z.base11 z.base12 z.base13 z.base16 z.base2 a0 a1 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut47 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base13 z.base15 z.base16 z.base17 a0 a1 z.base3 a3 z.base5 z.base9 ri
                · exact r3cut48 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut49 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut50 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut51 x a7 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 a1 a6 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut52 x extraHigh1 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 a6 z.base4 z.base5 z.base9 rf
                · exact r3cut47 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base13 z.base15 z.base16 z.base17 a0 a1 z.base3 a3 z.base5 z.base9 ri
                · exact r3cut48 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut49 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut50 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut55 x extraHigh0 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut56 x a7 z.base0 z.base11 z.base12 z.base13 z.base16 z.base2 a0 a1 a6 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut47 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base13 z.base15 z.base16 z.base17 a0 a1 z.base3 a3 z.base5 z.base9 ri
                · exact r3cut48 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut49 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut50 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut57 x a5 a7 z.base0 z.base10 z.base15 z.base16 z.base17 z.base2 a0 a1 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut58 x a5 a7 z.base0 z.base11 z.base12 z.base13 z.base16 z.base2 a0 a1 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut47 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base13 z.base15 z.base16 z.base17 a0 a1 z.base3 a3 z.base5 z.base9 ri
                · exact r3cut48 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut49 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut50 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut57 x a5 a7 z.base0 z.base10 z.base15 z.base16 z.base17 z.base2 a0 a1 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut58 x a5 a7 z.base0 z.base11 z.base12 z.base13 z.base16 z.base2 a0 a1 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut47 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base13 z.base15 z.base16 z.base17 a0 a1 z.base3 a3 z.base5 z.base9 ri
                · exact r3cut48 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut49 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut50 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut51 x a7 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 a1 a6 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut52 x extraHigh1 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 a6 z.base4 z.base5 z.base9 rf
                · exact r3cut47 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base13 z.base15 z.base16 z.base17 a0 a1 z.base3 a3 z.base5 z.base9 ri
                · exact r3cut48 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut49 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut50 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut55 x extraHigh0 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut56 x a7 z.base0 z.base11 z.base12 z.base13 z.base16 z.base2 a0 a1 a6 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut47 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base13 z.base15 z.base16 z.base17 a0 a1 z.base3 a3 z.base5 z.base9 ri
                · exact r3cut48 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut49 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut50 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut59 x a5 a7 z.base0 z.base11 z.base12 z.base13 z.base16 z.base2 a0 a1 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut60 x a7 z.base0 z.base11 z.base12 z.base13 z.base16 z.base2 a0 a1 a6 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut47 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base13 z.base15 z.base16 z.base17 a0 a1 z.base3 a3 z.base5 z.base9 ri
                · exact r3cut48 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut49 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut50 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut59 x a5 a7 z.base0 z.base11 z.base12 z.base13 z.base16 z.base2 a0 a1 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut61 x extraHigh0 a5 a7 z.base11 z.base12 z.base13 z.base16 z.base2 a0 a1 a2 a3 z.base4 z.base5 z.base6 z.base7 z.base9 rf
                · exact r3cut47 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base13 z.base15 z.base16 z.base17 a0 a1 z.base3 a3 z.base5 z.base9 ri
                · exact r3cut48 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut49 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut50 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base16 a0 a1 z.base3 a2 a3 z.base5 z.base9 ri
    · rcases z.shifted with a2|a2
      · rcases z.polar with a3|a3
        · rcases z.second with a4|a4
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut21 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut22 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut23 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut24 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut21 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut22 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut23 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut24 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
        · rcases z.second with a4|a4
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut21 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut22 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut23 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut24 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut21 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut22 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut23 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut24 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
      · rcases z.polar with a3|a3
        · rcases z.second with a4|a4
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut25 x extraHigh1 a5 a7 a4 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a3 z.base4 z.base5 z.base9 rf
                · exact r3cut26 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut25 x extraHigh1 a5 a7 a4 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a3 z.base4 z.base5 z.base9 rf
                · exact r3cut26 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut25 x extraHigh1 a5 a7 a4 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a3 z.base4 z.base5 z.base9 rf
                · exact r3cut26 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut25 x extraHigh1 a5 a7 a4 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a3 z.base4 z.base5 z.base9 rf
                · exact r3cut26 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut33 x a7 a4 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut34 x a7 z.base0 z.base10 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut35 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut36 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut37 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut38 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut37 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut38 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut33 x a7 a4 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut34 x a7 z.base0 z.base10 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut35 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut36 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut39 x extraHigh1 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut40 x a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut41 x a5 a7 z.base0 z.base10 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base9 rh rf
                · exact r3cut42 x a5 a7 a4 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 ri rd
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut43 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9
                · exact r3cut26 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut35 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut26 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut39 x extraHigh1 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut26 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut43 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9
                · exact r3cut26 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut37 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut34 x a7 z.base0 z.base10 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut35 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut36 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut37 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut38 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut37 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut38 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut41 x a5 a7 z.base0 z.base10 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base9 rh rf
                · exact r3cut34 x a7 z.base0 z.base10 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut35 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut36 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut39 x extraHigh1 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut40 x a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut41 x a5 a7 z.base0 z.base10 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base9 rh rf
                · exact r3cut44 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
        · rcases z.second with a4|a4
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut62 x a5 a7 z.base0 z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 a0 a2 z.base4 z.base5 z.base9 ri rd rf
                · exact r3cut63 x a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a1 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut55 x extraHigh0 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut63 x a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a1 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut62 x a5 a7 z.base0 z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 a0 a2 z.base4 z.base5 z.base9 ri rd rf
                · exact r3cut63 x a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a1 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut62 x a5 a7 z.base0 z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 a0 a2 z.base4 z.base5 z.base9 ri rd rf
                · exact r3cut63 x a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a1 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut53 x extraHigh0 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut68 x extraHigh1 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut53 x extraHigh0 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut68 x extraHigh1 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut53 x extraHigh0 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut68 x extraHigh1 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut53 x extraHigh0 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut68 x extraHigh1 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut69 x extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base14 z.base16 z.base2 a0 a1 a6 a3 z.base4 z.base5 z.base9
                · exact r3cut70 x a7 z.base0 z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 a0 a6 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut55 x extraHigh0 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut71 x extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut72 x a5 a7 z.base0 z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut73 x a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rh rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut72 x a5 a7 z.base0 z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut73 x a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rh rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut69 x extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base14 z.base16 z.base2 a0 a1 a6 a3 z.base4 z.base5 z.base9
                · exact r3cut70 x a7 z.base0 z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 a0 a6 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut55 x extraHigh0 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut71 x extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut74 x extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a2 a3 z.base4 z.base5 z.base9
                · exact r3cut75 x a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base8 z.base9 rh rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut76 x a5 a7 a4 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base8 z.base9 rh rf
                · exact r3cut77 x a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rh rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut62 x a5 a7 z.base0 z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 a0 a2 z.base4 z.base5 z.base9 ri rd rf
                · exact r3cut63 x a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a1 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut55 x extraHigh0 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut63 x a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a1 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut62 x a5 a7 z.base0 z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 a0 a2 z.base4 z.base5 z.base9 ri rd rf
                · exact r3cut63 x a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a1 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut62 x a5 a7 z.base0 z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 a0 a2 z.base4 z.base5 z.base9 ri rd rf
                · exact r3cut63 x a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a1 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut53 x extraHigh0 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut68 x extraHigh1 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut53 x extraHigh0 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut68 x extraHigh1 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut53 x extraHigh0 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut68 x extraHigh1 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut53 x extraHigh0 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut68 x extraHigh1 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut69 x extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base14 z.base16 z.base2 a0 a1 a6 a3 z.base4 z.base5 z.base9
                · exact r3cut70 x a7 z.base0 z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 a0 a6 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut55 x extraHigh0 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut71 x extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut72 x a5 a7 z.base0 z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut73 x a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rh rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut72 x a5 a7 z.base0 z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut73 x a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rh rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut69 x extraHigh0 extraHigh1 a7 z.base0 z.base11 z.base12 z.base13 z.base14 z.base16 z.base2 a0 a1 a6 a3 z.base4 z.base5 z.base9
                · exact r3cut70 x a7 z.base0 z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 a0 a6 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut55 x extraHigh0 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut71 x extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut74 x extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a2 a3 z.base4 z.base5 z.base9
                · exact r3cut75 x a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base8 z.base9 rh rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut78 x a5 a7 z.base0 z.base11 z.base12 z.base13 z.base14 z.base16 z.base2 a0 a1 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut77 x a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rh rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
    · rcases z.shifted with a2|a2
      · rcases z.polar with a3|a3
        · rcases z.second with a4|a4
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut21 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut22 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut23 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut24 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut21 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut22 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut23 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut24 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
        · rcases z.second with a4|a4
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut21 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut22 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut23 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut24 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut21 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut22 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut23 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut24 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
      · rcases z.polar with a3|a3
        · rcases z.second with a4|a4
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut25 x extraHigh1 a5 a7 a4 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a3 z.base4 z.base5 z.base9 rf
                · exact r3cut26 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut25 x extraHigh1 a5 a7 a4 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a3 z.base4 z.base5 z.base9 rf
                · exact r3cut26 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut25 x extraHigh1 a5 a7 a4 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a3 z.base4 z.base5 z.base9 rf
                · exact r3cut26 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut25 x extraHigh1 a5 a7 a4 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a3 z.base4 z.base5 z.base9 rf
                · exact r3cut26 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut33 x a7 a4 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut34 x a7 z.base0 z.base10 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut35 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut36 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut37 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut38 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut37 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut38 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut33 x a7 a4 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut34 x a7 z.base0 z.base10 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut35 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut36 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut39 x extraHigh1 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut40 x a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut41 x a5 a7 z.base0 z.base10 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base9 rh rf
                · exact r3cut42 x a5 a7 a4 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 ri rd
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut43 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9
                · exact r3cut26 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut35 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut26 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut39 x extraHigh1 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut26 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut43 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9
                · exact r3cut26 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut37 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut34 x a7 z.base0 z.base10 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut35 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut36 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut37 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut38 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut37 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut38 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut41 x a5 a7 z.base0 z.base10 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base9 rh rf
                · exact r3cut34 x a7 z.base0 z.base10 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut35 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut36 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut39 x extraHigh1 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut40 x a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut41 x a5 a7 z.base0 z.base10 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base9 rh rf
                · exact r3cut44 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut27 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut28 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut29 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut30 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
        · rcases z.second with a4|a4
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut62 x a5 a7 z.base0 z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 a0 a2 z.base4 z.base5 z.base9 ri rd rf
                · exact r3cut70 x a7 z.base0 z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 a0 a6 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut55 x extraHigh0 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut71 x extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut62 x a5 a7 z.base0 z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 a0 a2 z.base4 z.base5 z.base9 ri rd rf
                · exact r3cut75 x a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base8 z.base9 rh rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut62 x a5 a7 z.base0 z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 a0 a2 z.base4 z.base5 z.base9 ri rd rf
                · exact r3cut79 x a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut53 x extraHigh0 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut68 x extraHigh1 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut53 x extraHigh0 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut68 x extraHigh1 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut53 x extraHigh0 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut68 x extraHigh1 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut53 x extraHigh0 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut68 x extraHigh1 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut72 x a5 a7 z.base0 z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut70 x a7 z.base0 z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 a0 a6 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut55 x extraHigh0 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut71 x extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut72 x a5 a7 z.base0 z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut73 x a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rh rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut72 x a5 a7 z.base0 z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut73 x a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rh rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut76 x a5 a7 a4 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base8 z.base9 rh rf
                · exact r3cut70 x a7 z.base0 z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 a0 a6 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut55 x extraHigh0 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut71 x extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut74 x extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a2 a3 z.base4 z.base5 z.base9
                · exact r3cut75 x a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base8 z.base9 rh rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut76 x a5 a7 a4 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base8 z.base9 rh rf
                · exact r3cut77 x a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rh rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut62 x a5 a7 z.base0 z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 a0 a2 z.base4 z.base5 z.base9 ri rd rf
                · exact r3cut70 x a7 z.base0 z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 a0 a6 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut55 x extraHigh0 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut71 x extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut62 x a5 a7 z.base0 z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 a0 a2 z.base4 z.base5 z.base9 ri rd rf
                · exact r3cut75 x a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base8 z.base9 rh rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut62 x a5 a7 z.base0 z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 a0 a2 z.base4 z.base5 z.base9 ri rd rf
                · exact r3cut79 x a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut53 x extraHigh0 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut68 x extraHigh1 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut53 x extraHigh0 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut68 x extraHigh1 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut53 x extraHigh0 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut68 x extraHigh1 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut53 x extraHigh0 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut68 x extraHigh1 a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut72 x a5 a7 z.base0 z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut70 x a7 z.base0 z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 a0 a6 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut55 x extraHigh0 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut71 x extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut72 x a5 a7 z.base0 z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut73 x a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rh rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut72 x a5 a7 z.base0 z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut73 x a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rh rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut80 x a5 a7 z.base0 z.base11 z.base12 z.base13 z.base14 z.base16 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut70 x a7 z.base0 z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 a0 a6 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut55 x extraHigh0 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut71 x extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut74 x extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a2 a3 z.base4 z.base5 z.base9
                · exact r3cut75 x a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a3 z.base4 z.base5 z.base8 z.base9 rh rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut80 x a5 a7 z.base0 z.base11 z.base12 z.base13 z.base14 z.base16 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut77 x a5 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a3 z.base4 z.base5 z.base8 z.base9 rh rf
                · exact r3cut64 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut65 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut66 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut67 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base12 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
  · rcases z.fourth with a1|a1|a1
    · rcases z.shifted with a2|a2
      · rcases z.polar with a3|a3
        · rcases z.second with a4|a4
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut21 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut22 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut23 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut24 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut21 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut22 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut23 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut24 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
        · rcases z.second with a4|a4
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut21 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut22 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut23 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut24 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut21 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut22 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut23 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut24 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
      · rcases z.polar with a3|a3
        · rcases z.second with a4|a4
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut25 x extraHigh1 a5 a7 a4 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a3 z.base4 z.base5 z.base9 rf
                · exact r3cut46 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 z.base4 z.base5 z.base9 rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut25 x extraHigh1 a5 a7 a4 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a3 z.base4 z.base5 z.base9 rf
                · exact r3cut36 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut25 x extraHigh1 a5 a7 a4 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a3 z.base4 z.base5 z.base9 rf
                · exact r3cut46 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 z.base4 z.base5 z.base9 rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut25 x extraHigh1 a5 a7 a4 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a3 z.base4 z.base5 z.base9 rf
                · exact r3cut46 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 z.base4 z.base5 z.base9 rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut33 x a7 a4 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut52 x extraHigh1 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 a6 z.base4 z.base5 z.base9 rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut35 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut36 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut33 x a7 a4 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut42 x a5 a7 a4 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 ri rd
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut35 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut36 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut87 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut42 x a5 a7 a4 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 ri rd
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut87 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut42 x a5 a7 a4 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 ri rd
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut45 x a5 a7 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 a1 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut46 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 z.base4 z.base5 z.base9 rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut35 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut36 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut45 x a5 a7 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 a1 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut46 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 z.base4 z.base5 z.base9 rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut45 x a5 a7 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 a1 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut46 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 z.base4 z.base5 z.base9 rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut51 x a7 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 a1 a6 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut52 x extraHigh1 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 a6 z.base4 z.base5 z.base9 rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut35 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut36 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut51 x a7 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 a1 a6 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut52 x extraHigh1 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 a6 z.base4 z.base5 z.base9 rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut35 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut36 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut87 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut88 x a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a6 a2 a3 z.base4 z.base5 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut87 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut89 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
        · rcases z.second with a4|a4
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut45 x a5 a7 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 a1 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut46 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 z.base4 z.base5 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut91 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut92 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut93 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut45 x a5 a7 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 a1 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut46 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 z.base4 z.base5 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut91 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut92 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut93 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut45 x a5 a7 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 a1 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut46 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 z.base4 z.base5 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut91 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut92 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut93 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut45 x a5 a7 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 a1 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut46 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 z.base4 z.base5 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut91 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut92 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut93 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut51 x a7 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 a1 a6 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut52 x extraHigh1 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 a6 z.base4 z.base5 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut91 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut92 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut93 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut94 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut95 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut91 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut92 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut93 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut94 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut95 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut91 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut92 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut93 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut94 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut95 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut91 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut92 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut93 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut51 x a7 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 a1 a6 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut52 x extraHigh1 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 a6 z.base4 z.base5 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut91 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut92 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut93 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut91 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut92 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut93 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut91 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut92 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut93 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut91 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut92 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut93 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut51 x a7 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 a1 a6 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut52 x extraHigh1 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 a6 z.base4 z.base5 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut91 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut92 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut93 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut96 x a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a2 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut89 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut91 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut92 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut93 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut97 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut89 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut91 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut92 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut93 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut97 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut89 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut91 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut92 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut93 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut45 x a5 a7 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 a1 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut46 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 z.base4 z.base5 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut91 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut92 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut93 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut45 x a5 a7 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 a1 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut46 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 z.base4 z.base5 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut91 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut92 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut93 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut45 x a5 a7 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 a1 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut46 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 z.base4 z.base5 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut91 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut92 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut93 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut45 x a5 a7 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 a1 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut46 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 z.base4 z.base5 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut91 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut92 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut93 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut51 x a7 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 a1 a6 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut52 x extraHigh1 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 a6 z.base4 z.base5 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut91 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut92 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut93 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut94 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut95 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut91 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut92 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut93 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut94 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut95 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut91 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut92 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut93 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut94 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut95 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut91 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut92 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut93 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut51 x a7 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 a1 a6 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut52 x extraHigh1 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 a6 z.base4 z.base5 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut91 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut92 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut93 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut91 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut92 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut93 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut91 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut92 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut93 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut91 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut92 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut93 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut51 x a7 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 a1 a6 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut52 x extraHigh1 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a1 a6 z.base4 z.base5 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut91 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut92 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut93 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut96 x a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a2 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut89 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut91 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut92 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut93 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut97 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut89 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut91 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut92 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut93 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut97 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut89 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut91 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut92 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut93 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 a1 a0 z.base3 a2 a3 z.base5 z.base9 ri
    · rcases z.shifted with a2|a2
      · rcases z.polar with a3|a3
        · rcases z.second with a4|a4
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut21 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut22 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut23 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut24 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut21 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut22 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut23 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut24 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
        · rcases z.second with a4|a4
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut21 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut22 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut23 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut24 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut21 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut22 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut23 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut24 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
      · rcases z.polar with a3|a3
        · rcases z.second with a4|a4
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut25 x extraHigh1 a5 a7 a4 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a3 z.base4 z.base5 z.base9 rf
                · exact r3cut98 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut25 x extraHigh1 a5 a7 a4 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a3 z.base4 z.base5 z.base9 rf
                · exact r3cut36 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut25 x extraHigh1 a5 a7 a4 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a3 z.base4 z.base5 z.base9 rf
                · exact r3cut88 x a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a6 a2 a3 z.base4 z.base5 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut25 x extraHigh1 a5 a7 a4 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a3 z.base4 z.base5 z.base9 rf
                · exact r3cut98 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut33 x a7 a4 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut35 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut36 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut33 x a7 a4 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut42 x a5 a7 a4 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 ri rd
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut35 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut36 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut87 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut42 x a5 a7 a4 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 ri rd
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut87 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut42 x a5 a7 a4 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 ri rd
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut99 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut98 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut35 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut36 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut99 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut88 x a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a6 a2 a3 z.base4 z.base5 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut99 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut98 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut35 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut36 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut87 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut89 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut35 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut36 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut87 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut88 x a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a6 a2 a3 z.base4 z.base5 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut87 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut89 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
        · rcases z.second with a4|a4
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut99 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut98 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut96 x a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a2 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut98 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut99 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut98 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut99 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut98 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut94 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut95 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut94 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut95 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut94 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut95 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut94 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut95 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut97 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut89 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut96 x a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a2 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut89 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut97 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut89 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut97 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut89 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut99 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut98 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut96 x a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a2 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut98 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut99 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut98 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut99 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut98 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut94 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut95 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut94 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut95 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut94 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut95 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut94 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut95 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut97 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut89 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut96 x a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a2 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut89 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut97 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut89 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut97 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut89 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
    · rcases z.shifted with a2|a2
      · rcases z.polar with a3|a3
        · rcases z.second with a4|a4
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut21 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut22 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut23 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut24 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut21 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut22 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut23 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut24 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
        · rcases z.second with a4|a4
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut21 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut22 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut23 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut24 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut4 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut5 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut11 x extraHigh0 extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut13 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut18 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut19 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut15 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut12 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut16 x extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9
                · exact r3cut17 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut21 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut22 x a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut23 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut24 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 z.base4 z.base5 z.base8 z.base9 ri
                · exact r3cut6 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut7 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut8 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
                · exact r3cut9 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 a2 z.base5 z.base8 z.base9 ri
      · rcases z.polar with a3|a3
        · rcases z.second with a4|a4
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut25 x extraHigh1 a5 a7 a4 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a3 z.base4 z.base5 z.base9 rf
                · exact r3cut98 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut25 x extraHigh1 a5 a7 a4 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a3 z.base4 z.base5 z.base9 rf
                · exact r3cut36 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut25 x extraHigh1 a5 a7 a4 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a3 z.base4 z.base5 z.base9 rf
                · exact r3cut88 x a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a6 a2 a3 z.base4 z.base5 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut25 x extraHigh1 a5 a7 a4 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a3 z.base4 z.base5 z.base9 rf
                · exact r3cut98 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut33 x a7 a4 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut35 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut36 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut33 x a7 a4 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut42 x a5 a7 a4 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 ri rd
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut35 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut36 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut87 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut42 x a5 a7 a4 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 ri rd
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut87 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut42 x a5 a7 a4 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 ri rd
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut99 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut98 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut35 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut36 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut99 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut88 x a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a6 a2 a3 z.base4 z.base5 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut99 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut98 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut31 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut32 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut35 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut36 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut87 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut89 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut35 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut36 x extraHigh0 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a6 a2 a3 z.base4 z.base5 z.base8 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut87 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut88 x a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base16 z.base2 a0 a6 a2 a3 z.base4 z.base5 z.base9 rh
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut87 x extraHigh0 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 a2 a3 z.base4 z.base5 z.base9 rh ri
                · exact r3cut89 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut81 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut82 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut83 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut84 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
        · rcases z.second with a4|a4
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut99 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut98 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut96 x a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a2 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut98 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut99 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut98 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut99 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut98 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut94 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut95 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut94 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut95 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut94 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut95 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut94 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut95 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut97 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut89 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut96 x a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a2 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut89 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut97 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut89 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut97 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut89 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
          · rcases z.price with a5|a5|a5|a5|a5|a5
            · exact r3cut0 x a100 a5 z.base2 z.base4 z.base6 z.base7
            · exact r3cut1 x a100 a106 a5 z.base2 z.base4 z.base6 z.base7
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut3 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut99 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut98 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut96 x a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a2 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut98 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut99 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut98 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut99 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut98 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut10 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut94 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut95 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut94 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut95 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut94 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut95 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut94 x a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut95 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut14 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut85 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut86 x extraHigh1 a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base16 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
            · rcases z.price6410 with a6|a6|a6|a6|a6|a6
              · exact r3cut2 x a100 a6 z.base2 z.base4 z.base6 z.base7
              · exact r3cut20 x a100 a5 z.base0 z.base2 a6 z.base4 z.base5
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut97 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut89 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut96 x a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a6 a2 a3 z.base4 z.base5 z.base9 ri rf
                · exact r3cut89 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut97 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut89 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
              · rcases price with a7|a7|a7|a7|a7|a7
                · exact r3cut97 x extraHigh1 a5 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 z.base2 a0 a2 a3 z.base4 z.base5 z.base9 ri
                · exact r3cut89 x a5 a7 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 a0 z.base4 z.base5 z.base8 z.base9 ri rf
                · exact r3cut90 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut100 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut101 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri
                · exact r3cut102 x a106 extraHigh0 extraHigh1 a7 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 a0 z.base3 a2 a3 z.base5 z.base9 ri

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.transportLossCutsNative6412
