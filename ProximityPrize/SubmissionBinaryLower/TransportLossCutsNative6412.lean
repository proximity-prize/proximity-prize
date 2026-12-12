import ProximityPrize.SubmissionBinaryLower.DeepLossBudget6415
import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaTerminalPhysical
import ProximityPrize.SubmissionBinaryLower.BetaKernelTerminalTransportLossRows
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.transportLossCutsNative6412
def Aux100 (x : ℕ→ℚ) : Prop := 0≤x 1
def Aux101 (x : ℕ→ℚ) : Prop := x 2≤5540540
def Aux106 (x : ℕ→ℚ) : Prop := x 2≤5518542+2*x 6
private theorem cut0 (x : ℕ→ℚ)
    (h0 : Aux100 x)
    (h1 : flatWronskianNative6412.Predicate13 x)
    (h2 : terminalSmall.Predicate2 x)
    (h3 : terminalSmall.Predicate4 x)
    (h4 : terminalSmall.Predicate6 x)
    (h5 : terminalSmall.Predicate7 x) : False := by
  unfold Aux100 at h0
  unfold flatWronskianNative6412.Predicate13 at h1
  unfold terminalSmall.Predicate2 at h2
  unfold terminalSmall.Predicate4 at h3
  unfold terminalSmall.Predicate6 at h4
  unfold terminalSmall.Predicate7 at h5
  linarith only [h0, h1, h2, h3, h4, h5]

private theorem cut1 (x : ℕ→ℚ)
    (h0 : Aux100 x)
    (h1 : flatWronskianNative6412.Predicate18 x)
    (h2 : terminalSmall.Predicate2 x)
    (h3 : terminalSmall.Predicate4 x)
    (h4 : terminalSmall.Predicate5 x)
    (h5 : terminalSmall.Predicate6 x)
    (h6 : terminalSmall.Predicate7 x) : False := by
  unfold Aux100 at h0
  unfold flatWronskianNative6412.Predicate18 at h1
  unfold terminalSmall.Predicate2 at h2
  unfold terminalSmall.Predicate4 at h3
  unfold terminalSmall.Predicate5 at h4
  unfold terminalSmall.Predicate6 at h5
  unfold terminalSmall.Predicate7 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]

private theorem cut2 (x : ℕ→ℚ)
    (h0 : DeepLossBound6415 x)
    (h1 : flatWronskianNative6412.Predicate18 x)
    (h2 : terminalSmall.Predicate10 x)
    (h3 : terminalSmall.Predicate11 x)
    (h4 : terminalSmall.Predicate12 x)
    (h5 : terminalSmall.Predicate13 x)
    (h6 : terminalSmall.Predicate14 x)
    (h7 : terminalSmall.Predicate15 x)
    (h8 : terminalSmall.Predicate2 x)
    (h9 : terminalSmall.Predicate20 x)
    (h10 : terminalSmall.Predicate4 x)
    (h11 : terminalSmall.Predicate5 x)
    (h12 : terminalSmall.Predicate6 x)
    (h13 : terminalSmall.Predicate7 x)
    (h14 : terminalSmall.Predicate8 x)
    (h15 : terminalSmall.Predicate9 x)
    (h16 : terminalTransportLoss.Predicate1350 x)
    (h17 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold DeepLossBound6415 at h0
  unfold flatWronskianNative6412.Predicate18 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate20 at h9
  unfold terminalSmall.Predicate4 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate6 at h12
  unfold terminalSmall.Predicate7 at h13
  unfold terminalSmall.Predicate8 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1350 at h16
  unfold terminalTransportLoss.Predicate1352 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

private theorem cut3 (x : ℕ→ℚ)
    (h0 : DeepLossBound6415 x)
    (h1 : flatWronskianNative6412.Predicate18 x)
    (h2 : terminalSmall.Predicate10 x)
    (h3 : terminalSmall.Predicate12 x)
    (h4 : terminalSmall.Predicate13 x)
    (h5 : terminalSmall.Predicate14 x)
    (h6 : terminalSmall.Predicate15 x)
    (h7 : terminalSmall.Predicate17 x)
    (h8 : terminalSmall.Predicate2 x)
    (h9 : terminalSmall.Predicate20 x)
    (h10 : terminalSmall.Predicate4 x)
    (h11 : terminalSmall.Predicate5 x)
    (h12 : terminalSmall.Predicate6 x)
    (h13 : terminalSmall.Predicate7 x)
    (h14 : terminalSmall.Predicate8 x)
    (h15 : terminalSmall.Predicate9 x)
    (h16 : terminalTransportLoss.Predicate1350 x)
    (h17 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold DeepLossBound6415 at h0
  unfold flatWronskianNative6412.Predicate18 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate12 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate14 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate17 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate20 at h9
  unfold terminalSmall.Predicate4 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate6 at h12
  unfold terminalSmall.Predicate7 at h13
  unfold terminalSmall.Predicate8 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1350 at h16
  unfold terminalTransportLoss.Predicate1352 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

private theorem cut4 (x : ℕ→ℚ)
    (h0 : DeepLossBound6415 x)
    (h1 : flatWronskianNative6412.Predicate18 x)
    (h2 : terminalSmall.Predicate10 x)
    (h3 : terminalSmall.Predicate12 x)
    (h4 : terminalSmall.Predicate13 x)
    (h5 : terminalSmall.Predicate14 x)
    (h6 : terminalSmall.Predicate15 x)
    (h7 : terminalSmall.Predicate17 x)
    (h8 : terminalSmall.Predicate2 x)
    (h9 : terminalSmall.Predicate20 x)
    (h10 : terminalSmall.Predicate4 x)
    (h11 : terminalSmall.Predicate5 x)
    (h12 : terminalSmall.Predicate6 x)
    (h13 : terminalSmall.Predicate7 x)
    (h14 : terminalSmall.Predicate8 x)
    (h15 : terminalSmall.Predicate9 x)
    (h16 : terminalTransportLoss.Predicate1350 x)
    (h17 : terminalTransportLoss.Predicate1351 x) : False := by
  unfold DeepLossBound6415 at h0
  unfold flatWronskianNative6412.Predicate18 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate12 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate14 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate17 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate20 at h9
  unfold terminalSmall.Predicate4 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate6 at h12
  unfold terminalSmall.Predicate7 at h13
  unfold terminalSmall.Predicate8 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1350 at h16
  unfold terminalTransportLoss.Predicate1351 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

private theorem cut5 (x : ℕ→ℚ)
    (h0 : DeepLossBound6415 x)
    (h1 : flatWronskianNative6412.Predicate18 x)
    (h2 : terminalSmall.Predicate10 x)
    (h3 : terminalSmall.Predicate11 x)
    (h4 : terminalSmall.Predicate13 x)
    (h5 : terminalSmall.Predicate14 x)
    (h6 : terminalSmall.Predicate15 x)
    (h7 : terminalSmall.Predicate2 x)
    (h8 : terminalSmall.Predicate24 x)
    (h9 : terminalSmall.Predicate4 x)
    (h10 : terminalSmall.Predicate5 x)
    (h11 : terminalSmall.Predicate6 x)
    (h12 : terminalSmall.Predicate7 x)
    (h13 : terminalSmall.Predicate8 x)
    (h14 : terminalSmall.Predicate9 x)
    (h15 : terminalTransportLoss.Predicate1350 x)
    (h16 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold DeepLossBound6415 at h0
  unfold flatWronskianNative6412.Predicate18 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate14 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate2 at h7
  unfold terminalSmall.Predicate24 at h8
  unfold terminalSmall.Predicate4 at h9
  unfold terminalSmall.Predicate5 at h10
  unfold terminalSmall.Predicate6 at h11
  unfold terminalSmall.Predicate7 at h12
  unfold terminalSmall.Predicate8 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1350 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]

private theorem cut6 (x : ℕ→ℚ)
    (h0 : DeepLossBound6415 x)
    (h1 : flatWronskianNative6412.Predicate18 x)
    (h2 : terminalSmall.Predicate10 x)
    (h3 : terminalSmall.Predicate14 x)
    (h4 : terminalSmall.Predicate15 x)
    (h5 : terminalSmall.Predicate17 x)
    (h6 : terminalSmall.Predicate2 x)
    (h7 : terminalSmall.Predicate21 x)
    (h8 : terminalSmall.Predicate4 x)
    (h9 : terminalSmall.Predicate5 x)
    (h10 : terminalSmall.Predicate6 x)
    (h11 : terminalSmall.Predicate7 x)
    (h12 : terminalSmall.Predicate9 x)
    (h13 : terminalTransportLoss.Predicate1350 x)
    (h14 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold DeepLossBound6415 at h0
  unfold flatWronskianNative6412.Predicate18 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate14 at h3
  unfold terminalSmall.Predicate15 at h4
  unfold terminalSmall.Predicate17 at h5
  unfold terminalSmall.Predicate2 at h6
  unfold terminalSmall.Predicate21 at h7
  unfold terminalSmall.Predicate4 at h8
  unfold terminalSmall.Predicate5 at h9
  unfold terminalSmall.Predicate6 at h10
  unfold terminalSmall.Predicate7 at h11
  unfold terminalSmall.Predicate9 at h12
  unfold terminalTransportLoss.Predicate1350 at h13
  unfold terminalTransportLoss.Predicate1352 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private theorem cut7 (x : ℕ→ℚ)
    (h0 : DeepLossBound6415 x)
    (h1 : flatWronskianNative6412.Predicate18 x)
    (h2 : terminalSmall.Predicate10 x)
    (h3 : terminalSmall.Predicate13 x)
    (h4 : terminalSmall.Predicate14 x)
    (h5 : terminalSmall.Predicate15 x)
    (h6 : terminalSmall.Predicate17 x)
    (h7 : terminalSmall.Predicate2 x)
    (h8 : terminalSmall.Predicate24 x)
    (h9 : terminalSmall.Predicate4 x)
    (h10 : terminalSmall.Predicate5 x)
    (h11 : terminalSmall.Predicate6 x)
    (h12 : terminalSmall.Predicate7 x)
    (h13 : terminalSmall.Predicate8 x)
    (h14 : terminalSmall.Predicate9 x)
    (h15 : terminalTransportLoss.Predicate1350 x)
    (h16 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold DeepLossBound6415 at h0
  unfold flatWronskianNative6412.Predicate18 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate13 at h3
  unfold terminalSmall.Predicate14 at h4
  unfold terminalSmall.Predicate15 at h5
  unfold terminalSmall.Predicate17 at h6
  unfold terminalSmall.Predicate2 at h7
  unfold terminalSmall.Predicate24 at h8
  unfold terminalSmall.Predicate4 at h9
  unfold terminalSmall.Predicate5 at h10
  unfold terminalSmall.Predicate6 at h11
  unfold terminalSmall.Predicate7 at h12
  unfold terminalSmall.Predicate8 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1350 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]

private theorem cut8 (x : ℕ→ℚ)
    (h0 : DeepLossBound6415 x)
    (h1 : flatWronskianNative6412.Predicate18 x)
    (h2 : terminalSmall.Predicate1 x)
    (h3 : terminalSmall.Predicate10 x)
    (h4 : terminalSmall.Predicate13 x)
    (h5 : terminalSmall.Predicate14 x)
    (h6 : terminalSmall.Predicate15 x)
    (h7 : terminalSmall.Predicate17 x)
    (h8 : terminalSmall.Predicate2 x)
    (h9 : terminalSmall.Predicate24 x)
    (h10 : terminalSmall.Predicate4 x)
    (h11 : terminalSmall.Predicate5 x)
    (h12 : terminalSmall.Predicate6 x)
    (h13 : terminalSmall.Predicate7 x)
    (h14 : terminalSmall.Predicate8 x)
    (h15 : terminalSmall.Predicate9 x)
    (h16 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold DeepLossBound6415 at h0
  unfold flatWronskianNative6412.Predicate18 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate14 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate17 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate4 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate6 at h12
  unfold terminalSmall.Predicate7 at h13
  unfold terminalSmall.Predicate8 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]

private theorem cut9 (x : ℕ→ℚ)
    (h0 : DeepLossBound6415 x)
    (h1 : flatWronskianNative6412.Predicate18 x)
    (h2 : terminalSmall.Predicate10 x)
    (h3 : terminalSmall.Predicate13 x)
    (h4 : terminalSmall.Predicate14 x)
    (h5 : terminalSmall.Predicate15 x)
    (h6 : terminalSmall.Predicate17 x)
    (h7 : terminalSmall.Predicate2 x)
    (h8 : terminalSmall.Predicate24 x)
    (h9 : terminalSmall.Predicate4 x)
    (h10 : terminalSmall.Predicate5 x)
    (h11 : terminalSmall.Predicate6 x)
    (h12 : terminalSmall.Predicate7 x)
    (h13 : terminalSmall.Predicate8 x)
    (h14 : terminalSmall.Predicate9 x)
    (h15 : terminalTransportLoss.Predicate1350 x)
    (h16 : terminalTransportLoss.Predicate1351 x) : False := by
  unfold DeepLossBound6415 at h0
  unfold flatWronskianNative6412.Predicate18 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate13 at h3
  unfold terminalSmall.Predicate14 at h4
  unfold terminalSmall.Predicate15 at h5
  unfold terminalSmall.Predicate17 at h6
  unfold terminalSmall.Predicate2 at h7
  unfold terminalSmall.Predicate24 at h8
  unfold terminalSmall.Predicate4 at h9
  unfold terminalSmall.Predicate5 at h10
  unfold terminalSmall.Predicate6 at h11
  unfold terminalSmall.Predicate7 at h12
  unfold terminalSmall.Predicate8 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1350 at h15
  unfold terminalTransportLoss.Predicate1351 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]

private theorem cut10 (x : ℕ→ℚ)
    (h0 : Aux106 x)
    (h1 : DeepLossBound6415 x)
    (h2 : flatWronskianNative6412.Predicate19 x)
    (h3 : terminalSmall.Predicate0 x)
    (h4 : terminalSmall.Predicate1 x)
    (h5 : terminalSmall.Predicate10 x)
    (h6 : terminalSmall.Predicate13 x)
    (h7 : terminalSmall.Predicate15 x)
    (h8 : terminalSmall.Predicate16 x)
    (h9 : terminalSmall.Predicate17 x)
    (h10 : terminalSmall.Predicate3 x)
    (h11 : terminalSmall.Predicate32 x)
    (h12 : terminalSmall.Predicate5 x)
    (h13 : terminalSmall.Predicate6 x)
    (h14 : terminalSmall.Predicate9 x)
    (h15 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold DeepLossBound6415 at h1
  unfold flatWronskianNative6412.Predicate19 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate17 at h9
  unfold terminalSmall.Predicate3 at h10
  unfold terminalSmall.Predicate32 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate6 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

private theorem cut11 (x : ℕ→ℚ)
    (h0 : Aux106 x)
    (h1 : DeepLossBound6415 x)
    (h2 : flatWronskianNative6412.Predicate19 x)
    (h3 : terminalSmall.Predicate0 x)
    (h4 : terminalSmall.Predicate1 x)
    (h5 : terminalSmall.Predicate10 x)
    (h6 : terminalSmall.Predicate11 x)
    (h7 : terminalSmall.Predicate13 x)
    (h8 : terminalSmall.Predicate14 x)
    (h9 : terminalSmall.Predicate15 x)
    (h10 : terminalSmall.Predicate16 x)
    (h11 : terminalSmall.Predicate20 x)
    (h12 : terminalSmall.Predicate3 x)
    (h13 : terminalSmall.Predicate33 x)
    (h14 : terminalSmall.Predicate34 x)
    (h15 : terminalSmall.Predicate5 x)
    (h16 : terminalSmall.Predicate6 x)
    (h17 : terminalSmall.Predicate9 x)
    (h18 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold DeepLossBound6415 at h1
  unfold flatWronskianNative6412.Predicate19 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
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
  unfold terminalSmall.Predicate6 at h16
  unfold terminalSmall.Predicate9 at h17
  unfold terminalTransportLoss.Predicate1352 at h18
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

private theorem cut12 (x : ℕ→ℚ)
    (h0 : Aux106 x)
    (h1 : DeepLossBound6415 x)
    (h2 : flatWronskianNative6412.Predicate19 x)
    (h3 : terminalSmall.Predicate0 x)
    (h4 : terminalSmall.Predicate1 x)
    (h5 : terminalSmall.Predicate12 x)
    (h6 : terminalSmall.Predicate13 x)
    (h7 : terminalSmall.Predicate16 x)
    (h8 : terminalSmall.Predicate17 x)
    (h9 : terminalSmall.Predicate20 x)
    (h10 : terminalSmall.Predicate21 x)
    (h11 : terminalSmall.Predicate3 x)
    (h12 : terminalSmall.Predicate35 x)
    (h13 : terminalSmall.Predicate5 x)
    (h14 : terminalSmall.Predicate6 x)
    (h15 : terminalSmall.Predicate8 x)
    (h16 : terminalSmall.Predicate9 x)
    (h17 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold DeepLossBound6415 at h1
  unfold flatWronskianNative6412.Predicate19 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
  unfold terminalSmall.Predicate12 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate17 at h8
  unfold terminalSmall.Predicate20 at h9
  unfold terminalSmall.Predicate21 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate35 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate6 at h14
  unfold terminalSmall.Predicate8 at h15
  unfold terminalSmall.Predicate9 at h16
  unfold terminalTransportLoss.Predicate1352 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

private theorem cut13 (x : ℕ→ℚ)
    (h0 : Aux106 x)
    (h1 : DeepLossBound6415 x)
    (h2 : flatWronskianNative6412.Predicate19 x)
    (h3 : terminalSmall.Predicate0 x)
    (h4 : terminalSmall.Predicate1 x)
    (h5 : terminalSmall.Predicate12 x)
    (h6 : terminalSmall.Predicate13 x)
    (h7 : terminalSmall.Predicate14 x)
    (h8 : terminalSmall.Predicate16 x)
    (h9 : terminalSmall.Predicate17 x)
    (h10 : terminalSmall.Predicate20 x)
    (h11 : terminalSmall.Predicate3 x)
    (h12 : terminalSmall.Predicate33 x)
    (h13 : terminalSmall.Predicate35 x)
    (h14 : terminalSmall.Predicate5 x)
    (h15 : terminalSmall.Predicate6 x)
    (h16 : terminalSmall.Predicate9 x)
    (h17 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold DeepLossBound6415 at h1
  unfold flatWronskianNative6412.Predicate19 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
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
  unfold terminalSmall.Predicate6 at h15
  unfold terminalSmall.Predicate9 at h16
  unfold terminalTransportLoss.Predicate1352 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

private theorem cut14 (x : ℕ→ℚ)
    (h0 : Aux106 x)
    (h1 : flatWronskianNative6412.Predicate19 x)
    (h2 : terminalSmall.Predicate0 x)
    (h3 : terminalSmall.Predicate1 x)
    (h4 : terminalSmall.Predicate10 x)
    (h5 : terminalSmall.Predicate11 x)
    (h6 : terminalSmall.Predicate13 x)
    (h7 : terminalSmall.Predicate14 x)
    (h8 : terminalSmall.Predicate15 x)
    (h9 : terminalSmall.Predicate16 x)
    (h10 : terminalSmall.Predicate20 x)
    (h11 : terminalSmall.Predicate3 x)
    (h12 : terminalSmall.Predicate33 x)
    (h13 : terminalSmall.Predicate34 x)
    (h14 : terminalSmall.Predicate5 x)
    (h15 : terminalSmall.Predicate9 x)
    (h16 : terminalTransportLoss.Predicate1352 x)
    (h17 : terminalTransportLoss.Predicate26 x) : False := by
  unfold Aux106 at h0
  unfold flatWronskianNative6412.Predicate19 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate1 at h3
  unfold terminalSmall.Predicate10 at h4
  unfold terminalSmall.Predicate11 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate14 at h7
  unfold terminalSmall.Predicate15 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate20 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate34 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate26 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

private theorem cut15 (x : ℕ→ℚ)
    (h0 : Aux106 x)
    (h1 : DeepLossBound6415 x)
    (h2 : flatWronskianNative6412.Predicate19 x)
    (h3 : terminalSmall.Predicate0 x)
    (h4 : terminalSmall.Predicate1 x)
    (h5 : terminalSmall.Predicate10 x)
    (h6 : terminalSmall.Predicate11 x)
    (h7 : terminalSmall.Predicate13 x)
    (h8 : terminalSmall.Predicate14 x)
    (h9 : terminalSmall.Predicate15 x)
    (h10 : terminalSmall.Predicate16 x)
    (h11 : terminalSmall.Predicate21 x)
    (h12 : terminalSmall.Predicate3 x)
    (h13 : terminalSmall.Predicate33 x)
    (h14 : terminalSmall.Predicate34 x)
    (h15 : terminalSmall.Predicate5 x)
    (h16 : terminalSmall.Predicate6 x)
    (h17 : terminalSmall.Predicate9 x)
    (h18 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold DeepLossBound6415 at h1
  unfold flatWronskianNative6412.Predicate19 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate15 at h9
  unfold terminalSmall.Predicate16 at h10
  unfold terminalSmall.Predicate21 at h11
  unfold terminalSmall.Predicate3 at h12
  unfold terminalSmall.Predicate33 at h13
  unfold terminalSmall.Predicate34 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate6 at h16
  unfold terminalSmall.Predicate9 at h17
  unfold terminalTransportLoss.Predicate1352 at h18
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

private theorem cut16 (x : ℕ→ℚ)
    (h0 : Aux106 x)
    (h1 : DeepLossBound6415 x)
    (h2 : flatWronskianNative6412.Predicate19 x)
    (h3 : terminalSmall.Predicate0 x)
    (h4 : terminalSmall.Predicate1 x)
    (h5 : terminalSmall.Predicate10 x)
    (h6 : terminalSmall.Predicate11 x)
    (h7 : terminalSmall.Predicate12 x)
    (h8 : terminalSmall.Predicate13 x)
    (h9 : terminalSmall.Predicate14 x)
    (h10 : terminalSmall.Predicate16 x)
    (h11 : terminalSmall.Predicate24 x)
    (h12 : terminalSmall.Predicate3 x)
    (h13 : terminalSmall.Predicate33 x)
    (h14 : terminalSmall.Predicate35 x)
    (h15 : terminalSmall.Predicate5 x)
    (h16 : terminalSmall.Predicate6 x)
    (h17 : terminalSmall.Predicate9 x)
    (h18 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold DeepLossBound6415 at h1
  unfold flatWronskianNative6412.Predicate19 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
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
  unfold terminalSmall.Predicate6 at h16
  unfold terminalSmall.Predicate9 at h17
  unfold terminalTransportLoss.Predicate1352 at h18
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

private theorem cut17 (x : ℕ→ℚ)
    (h0 : Aux106 x)
    (h1 : DeepLossBound6415 x)
    (h2 : flatWronskianNative6412.Predicate19 x)
    (h3 : terminalSmall.Predicate0 x)
    (h4 : terminalSmall.Predicate1 x)
    (h5 : terminalSmall.Predicate10 x)
    (h6 : terminalSmall.Predicate11 x)
    (h7 : terminalSmall.Predicate13 x)
    (h8 : terminalSmall.Predicate14 x)
    (h9 : terminalSmall.Predicate15 x)
    (h10 : terminalSmall.Predicate16 x)
    (h11 : terminalSmall.Predicate24 x)
    (h12 : terminalSmall.Predicate3 x)
    (h13 : terminalSmall.Predicate33 x)
    (h14 : terminalSmall.Predicate34 x)
    (h15 : terminalSmall.Predicate5 x)
    (h16 : terminalSmall.Predicate6 x)
    (h17 : terminalSmall.Predicate9 x)
    (h18 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold DeepLossBound6415 at h1
  unfold flatWronskianNative6412.Predicate19 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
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
  unfold terminalSmall.Predicate6 at h16
  unfold terminalSmall.Predicate9 at h17
  unfold terminalTransportLoss.Predicate1352 at h18
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

private theorem cut18 (x : ℕ→ℚ)
    (h0 : Aux106 x)
    (h1 : flatWronskianNative6412.Predicate20 x)
    (h2 : terminalSmall.Predicate0 x)
    (h3 : terminalSmall.Predicate1 x)
    (h4 : terminalSmall.Predicate10 x)
    (h5 : terminalSmall.Predicate13 x)
    (h6 : terminalSmall.Predicate15 x)
    (h7 : terminalSmall.Predicate16 x)
    (h8 : terminalSmall.Predicate17 x)
    (h9 : terminalSmall.Predicate3 x)
    (h10 : terminalSmall.Predicate32 x)
    (h11 : terminalSmall.Predicate5 x)
    (h12 : terminalSmall.Predicate9 x)
    (h13 : terminalTransportLoss.Predicate1352 x)
    (h14 : terminalTransportLoss.Predicate26 x) : False := by
  unfold Aux106 at h0
  unfold flatWronskianNative6412.Predicate20 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate1 at h3
  unfold terminalSmall.Predicate10 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate17 at h8
  unfold terminalSmall.Predicate3 at h9
  unfold terminalSmall.Predicate32 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate9 at h12
  unfold terminalTransportLoss.Predicate1352 at h13
  unfold terminalTransportLoss.Predicate26 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private theorem cut19 (x : ℕ→ℚ)
    (h0 : Aux106 x)
    (h1 : DeepLossBound6415 x)
    (h2 : flatWronskianNative6412.Predicate20 x)
    (h3 : terminalSmall.Predicate0 x)
    (h4 : terminalSmall.Predicate1 x)
    (h5 : terminalSmall.Predicate10 x)
    (h6 : terminalSmall.Predicate11 x)
    (h7 : terminalSmall.Predicate13 x)
    (h8 : terminalSmall.Predicate14 x)
    (h9 : terminalSmall.Predicate15 x)
    (h10 : terminalSmall.Predicate16 x)
    (h11 : terminalSmall.Predicate20 x)
    (h12 : terminalSmall.Predicate3 x)
    (h13 : terminalSmall.Predicate33 x)
    (h14 : terminalSmall.Predicate34 x)
    (h15 : terminalSmall.Predicate5 x)
    (h16 : terminalSmall.Predicate6 x)
    (h17 : terminalSmall.Predicate9 x)
    (h18 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold DeepLossBound6415 at h1
  unfold flatWronskianNative6412.Predicate20 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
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
  unfold terminalSmall.Predicate6 at h16
  unfold terminalSmall.Predicate9 at h17
  unfold terminalTransportLoss.Predicate1352 at h18
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

private theorem cut20 (x : ℕ→ℚ)
    (h0 : Aux106 x)
    (h1 : DeepLossBound6415 x)
    (h2 : flatWronskianNative6412.Predicate20 x)
    (h3 : terminalSmall.Predicate0 x)
    (h4 : terminalSmall.Predicate1 x)
    (h5 : terminalSmall.Predicate12 x)
    (h6 : terminalSmall.Predicate13 x)
    (h7 : terminalSmall.Predicate16 x)
    (h8 : terminalSmall.Predicate17 x)
    (h9 : terminalSmall.Predicate20 x)
    (h10 : terminalSmall.Predicate21 x)
    (h11 : terminalSmall.Predicate3 x)
    (h12 : terminalSmall.Predicate35 x)
    (h13 : terminalSmall.Predicate5 x)
    (h14 : terminalSmall.Predicate6 x)
    (h15 : terminalSmall.Predicate8 x)
    (h16 : terminalSmall.Predicate9 x)
    (h17 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold DeepLossBound6415 at h1
  unfold flatWronskianNative6412.Predicate20 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
  unfold terminalSmall.Predicate12 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate17 at h8
  unfold terminalSmall.Predicate20 at h9
  unfold terminalSmall.Predicate21 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate35 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate6 at h14
  unfold terminalSmall.Predicate8 at h15
  unfold terminalSmall.Predicate9 at h16
  unfold terminalTransportLoss.Predicate1352 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

private theorem cut21 (x : ℕ→ℚ)
    (h0 : Aux106 x)
    (h1 : DeepLossBound6415 x)
    (h2 : flatWronskianNative6412.Predicate20 x)
    (h3 : terminalSmall.Predicate0 x)
    (h4 : terminalSmall.Predicate1 x)
    (h5 : terminalSmall.Predicate10 x)
    (h6 : terminalSmall.Predicate13 x)
    (h7 : terminalSmall.Predicate15 x)
    (h8 : terminalSmall.Predicate16 x)
    (h9 : terminalSmall.Predicate17 x)
    (h10 : terminalSmall.Predicate3 x)
    (h11 : terminalSmall.Predicate32 x)
    (h12 : terminalSmall.Predicate5 x)
    (h13 : terminalSmall.Predicate6 x)
    (h14 : terminalSmall.Predicate9 x)
    (h15 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold DeepLossBound6415 at h1
  unfold flatWronskianNative6412.Predicate20 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate17 at h9
  unfold terminalSmall.Predicate3 at h10
  unfold terminalSmall.Predicate32 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate6 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

private theorem cut22 (x : ℕ→ℚ)
    (h0 : Aux106 x)
    (h1 : flatWronskianNative6412.Predicate20 x)
    (h2 : terminalSmall.Predicate0 x)
    (h3 : terminalSmall.Predicate1 x)
    (h4 : terminalSmall.Predicate10 x)
    (h5 : terminalSmall.Predicate11 x)
    (h6 : terminalSmall.Predicate13 x)
    (h7 : terminalSmall.Predicate14 x)
    (h8 : terminalSmall.Predicate15 x)
    (h9 : terminalSmall.Predicate16 x)
    (h10 : terminalSmall.Predicate20 x)
    (h11 : terminalSmall.Predicate3 x)
    (h12 : terminalSmall.Predicate33 x)
    (h13 : terminalSmall.Predicate34 x)
    (h14 : terminalSmall.Predicate5 x)
    (h15 : terminalSmall.Predicate9 x)
    (h16 : terminalTransportLoss.Predicate1352 x)
    (h17 : terminalTransportLoss.Predicate26 x) : False := by
  unfold Aux106 at h0
  unfold flatWronskianNative6412.Predicate20 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate1 at h3
  unfold terminalSmall.Predicate10 at h4
  unfold terminalSmall.Predicate11 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate14 at h7
  unfold terminalSmall.Predicate15 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate20 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate34 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate26 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

private theorem cut23 (x : ℕ→ℚ)
    (h0 : Aux106 x)
    (h1 : DeepLossBound6415 x)
    (h2 : flatWronskianNative6412.Predicate20 x)
    (h3 : terminalSmall.Predicate0 x)
    (h4 : terminalSmall.Predicate1 x)
    (h5 : terminalSmall.Predicate12 x)
    (h6 : terminalSmall.Predicate13 x)
    (h7 : terminalSmall.Predicate14 x)
    (h8 : terminalSmall.Predicate16 x)
    (h9 : terminalSmall.Predicate17 x)
    (h10 : terminalSmall.Predicate20 x)
    (h11 : terminalSmall.Predicate3 x)
    (h12 : terminalSmall.Predicate33 x)
    (h13 : terminalSmall.Predicate35 x)
    (h14 : terminalSmall.Predicate5 x)
    (h15 : terminalSmall.Predicate6 x)
    (h16 : terminalSmall.Predicate9 x)
    (h17 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold DeepLossBound6415 at h1
  unfold flatWronskianNative6412.Predicate20 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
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
  unfold terminalSmall.Predicate6 at h15
  unfold terminalSmall.Predicate9 at h16
  unfold terminalTransportLoss.Predicate1352 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

private theorem cut24 (x : ℕ→ℚ)
    (h0 : Aux106 x)
    (h1 : DeepLossBound6415 x)
    (h2 : flatWronskianNative6412.Predicate20 x)
    (h3 : terminalSmall.Predicate0 x)
    (h4 : terminalSmall.Predicate1 x)
    (h5 : terminalSmall.Predicate10 x)
    (h6 : terminalSmall.Predicate11 x)
    (h7 : terminalSmall.Predicate13 x)
    (h8 : terminalSmall.Predicate14 x)
    (h9 : terminalSmall.Predicate15 x)
    (h10 : terminalSmall.Predicate16 x)
    (h11 : terminalSmall.Predicate24 x)
    (h12 : terminalSmall.Predicate3 x)
    (h13 : terminalSmall.Predicate33 x)
    (h14 : terminalSmall.Predicate34 x)
    (h15 : terminalSmall.Predicate5 x)
    (h16 : terminalSmall.Predicate6 x)
    (h17 : terminalSmall.Predicate9 x)
    (h18 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold DeepLossBound6415 at h1
  unfold flatWronskianNative6412.Predicate20 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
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
  unfold terminalSmall.Predicate6 at h16
  unfold terminalSmall.Predicate9 at h17
  unfold terminalTransportLoss.Predicate1352 at h18
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

private theorem cut25 (x : ℕ→ℚ)
    (h0 : Aux106 x)
    (h1 : DeepLossBound6415 x)
    (h2 : flatWronskianNative6412.Predicate20 x)
    (h3 : terminalSmall.Predicate0 x)
    (h4 : terminalSmall.Predicate1 x)
    (h5 : terminalSmall.Predicate10 x)
    (h6 : terminalSmall.Predicate11 x)
    (h7 : terminalSmall.Predicate13 x)
    (h8 : terminalSmall.Predicate14 x)
    (h9 : terminalSmall.Predicate16 x)
    (h10 : terminalSmall.Predicate24 x)
    (h11 : terminalSmall.Predicate3 x)
    (h12 : terminalSmall.Predicate33 x)
    (h13 : terminalSmall.Predicate35 x)
    (h14 : terminalSmall.Predicate5 x)
    (h15 : terminalSmall.Predicate6 x)
    (h16 : terminalSmall.Predicate8 x)
    (h17 : terminalSmall.Predicate9 x)
    (h18 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold DeepLossBound6415 at h1
  unfold flatWronskianNative6412.Predicate20 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate24 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate6 at h15
  unfold terminalSmall.Predicate8 at h16
  unfold terminalSmall.Predicate9 at h17
  unfold terminalTransportLoss.Predicate1352 at h18
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

private theorem cut26 (x : ℕ→ℚ)
    (h0 : Aux106 x)
    (h1 : DeepLossBound6415 x)
    (h2 : flatWronskianNative6412.Predicate21 x)
    (h3 : terminalSmall.Predicate0 x)
    (h4 : terminalSmall.Predicate1 x)
    (h5 : terminalSmall.Predicate10 x)
    (h6 : terminalSmall.Predicate11 x)
    (h7 : terminalSmall.Predicate13 x)
    (h8 : terminalSmall.Predicate15 x)
    (h9 : terminalSmall.Predicate16 x)
    (h10 : terminalSmall.Predicate3 x)
    (h11 : terminalSmall.Predicate32 x)
    (h12 : terminalSmall.Predicate5 x)
    (h13 : terminalSmall.Predicate6 x)
    (h14 : terminalSmall.Predicate8 x)
    (h15 : terminalSmall.Predicate9 x)
    (h16 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold DeepLossBound6415 at h1
  unfold flatWronskianNative6412.Predicate21 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate15 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate3 at h10
  unfold terminalSmall.Predicate32 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate6 at h13
  unfold terminalSmall.Predicate8 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]

private theorem cut27 (x : ℕ→ℚ)
    (h0 : Aux106 x)
    (h1 : DeepLossBound6415 x)
    (h2 : flatWronskianNative6412.Predicate21 x)
    (h3 : terminalSmall.Predicate0 x)
    (h4 : terminalSmall.Predicate1 x)
    (h5 : terminalSmall.Predicate10 x)
    (h6 : terminalSmall.Predicate11 x)
    (h7 : terminalSmall.Predicate13 x)
    (h8 : terminalSmall.Predicate14 x)
    (h9 : terminalSmall.Predicate15 x)
    (h10 : terminalSmall.Predicate16 x)
    (h11 : terminalSmall.Predicate20 x)
    (h12 : terminalSmall.Predicate3 x)
    (h13 : terminalSmall.Predicate33 x)
    (h14 : terminalSmall.Predicate34 x)
    (h15 : terminalSmall.Predicate5 x)
    (h16 : terminalSmall.Predicate6 x)
    (h17 : terminalSmall.Predicate9 x)
    (h18 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold DeepLossBound6415 at h1
  unfold flatWronskianNative6412.Predicate21 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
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
  unfold terminalSmall.Predicate6 at h16
  unfold terminalSmall.Predicate9 at h17
  unfold terminalTransportLoss.Predicate1352 at h18
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

private theorem cut28 (x : ℕ→ℚ)
    (h0 : Aux106 x)
    (h1 : DeepLossBound6415 x)
    (h2 : flatWronskianNative6412.Predicate21 x)
    (h3 : terminalSmall.Predicate0 x)
    (h4 : terminalSmall.Predicate1 x)
    (h5 : terminalSmall.Predicate12 x)
    (h6 : terminalSmall.Predicate13 x)
    (h7 : terminalSmall.Predicate16 x)
    (h8 : terminalSmall.Predicate17 x)
    (h9 : terminalSmall.Predicate20 x)
    (h10 : terminalSmall.Predicate21 x)
    (h11 : terminalSmall.Predicate3 x)
    (h12 : terminalSmall.Predicate35 x)
    (h13 : terminalSmall.Predicate5 x)
    (h14 : terminalSmall.Predicate6 x)
    (h15 : terminalSmall.Predicate8 x)
    (h16 : terminalSmall.Predicate9 x)
    (h17 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold DeepLossBound6415 at h1
  unfold flatWronskianNative6412.Predicate21 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
  unfold terminalSmall.Predicate12 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate17 at h8
  unfold terminalSmall.Predicate20 at h9
  unfold terminalSmall.Predicate21 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate35 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate6 at h14
  unfold terminalSmall.Predicate8 at h15
  unfold terminalSmall.Predicate9 at h16
  unfold terminalTransportLoss.Predicate1352 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

private theorem cut29 (x : ℕ→ℚ)
    (h0 : Aux106 x)
    (h1 : DeepLossBound6415 x)
    (h2 : flatWronskianNative6412.Predicate21 x)
    (h3 : terminalSmall.Predicate0 x)
    (h4 : terminalSmall.Predicate1 x)
    (h5 : terminalSmall.Predicate12 x)
    (h6 : terminalSmall.Predicate13 x)
    (h7 : terminalSmall.Predicate14 x)
    (h8 : terminalSmall.Predicate16 x)
    (h9 : terminalSmall.Predicate17 x)
    (h10 : terminalSmall.Predicate20 x)
    (h11 : terminalSmall.Predicate3 x)
    (h12 : terminalSmall.Predicate33 x)
    (h13 : terminalSmall.Predicate35 x)
    (h14 : terminalSmall.Predicate5 x)
    (h15 : terminalSmall.Predicate6 x)
    (h16 : terminalSmall.Predicate9 x)
    (h17 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold DeepLossBound6415 at h1
  unfold flatWronskianNative6412.Predicate21 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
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
  unfold terminalSmall.Predicate6 at h15
  unfold terminalSmall.Predicate9 at h16
  unfold terminalTransportLoss.Predicate1352 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

private theorem cut30 (x : ℕ→ℚ)
    (h0 : Aux106 x)
    (h1 : DeepLossBound6415 x)
    (h2 : flatWronskianNative6412.Predicate21 x)
    (h3 : terminalSmall.Predicate0 x)
    (h4 : terminalSmall.Predicate1 x)
    (h5 : terminalSmall.Predicate10 x)
    (h6 : terminalSmall.Predicate13 x)
    (h7 : terminalSmall.Predicate15 x)
    (h8 : terminalSmall.Predicate16 x)
    (h9 : terminalSmall.Predicate17 x)
    (h10 : terminalSmall.Predicate3 x)
    (h11 : terminalSmall.Predicate32 x)
    (h12 : terminalSmall.Predicate5 x)
    (h13 : terminalSmall.Predicate6 x)
    (h14 : terminalSmall.Predicate9 x)
    (h15 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold DeepLossBound6415 at h1
  unfold flatWronskianNative6412.Predicate21 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate17 at h9
  unfold terminalSmall.Predicate3 at h10
  unfold terminalSmall.Predicate32 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate6 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

private theorem cut31 (x : ℕ→ℚ)
    (h0 : Aux106 x)
    (h1 : DeepLossBound6415 x)
    (h2 : flatWronskianNative6412.Predicate21 x)
    (h3 : terminalSmall.Predicate0 x)
    (h4 : terminalSmall.Predicate1 x)
    (h5 : terminalSmall.Predicate10 x)
    (h6 : terminalSmall.Predicate11 x)
    (h7 : terminalSmall.Predicate13 x)
    (h8 : terminalSmall.Predicate14 x)
    (h9 : terminalSmall.Predicate15 x)
    (h10 : terminalSmall.Predicate16 x)
    (h11 : terminalSmall.Predicate21 x)
    (h12 : terminalSmall.Predicate3 x)
    (h13 : terminalSmall.Predicate33 x)
    (h14 : terminalSmall.Predicate34 x)
    (h15 : terminalSmall.Predicate5 x)
    (h16 : terminalSmall.Predicate6 x)
    (h17 : terminalSmall.Predicate9 x)
    (h18 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold DeepLossBound6415 at h1
  unfold flatWronskianNative6412.Predicate21 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate15 at h9
  unfold terminalSmall.Predicate16 at h10
  unfold terminalSmall.Predicate21 at h11
  unfold terminalSmall.Predicate3 at h12
  unfold terminalSmall.Predicate33 at h13
  unfold terminalSmall.Predicate34 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate6 at h16
  unfold terminalSmall.Predicate9 at h17
  unfold terminalTransportLoss.Predicate1352 at h18
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

private theorem cut32 (x : ℕ→ℚ)
    (h0 : Aux106 x)
    (h1 : DeepLossBound6415 x)
    (h2 : flatWronskianNative6412.Predicate21 x)
    (h3 : terminalSmall.Predicate0 x)
    (h4 : terminalSmall.Predicate1 x)
    (h5 : terminalSmall.Predicate10 x)
    (h6 : terminalSmall.Predicate11 x)
    (h7 : terminalSmall.Predicate12 x)
    (h8 : terminalSmall.Predicate13 x)
    (h9 : terminalSmall.Predicate14 x)
    (h10 : terminalSmall.Predicate16 x)
    (h11 : terminalSmall.Predicate24 x)
    (h12 : terminalSmall.Predicate3 x)
    (h13 : terminalSmall.Predicate33 x)
    (h14 : terminalSmall.Predicate35 x)
    (h15 : terminalSmall.Predicate5 x)
    (h16 : terminalSmall.Predicate6 x)
    (h17 : terminalSmall.Predicate9 x)
    (h18 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold DeepLossBound6415 at h1
  unfold flatWronskianNative6412.Predicate21 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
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
  unfold terminalSmall.Predicate6 at h16
  unfold terminalSmall.Predicate9 at h17
  unfold terminalTransportLoss.Predicate1352 at h18
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

private theorem cut33 (x : ℕ→ℚ)
    (h0 : Aux106 x)
    (h1 : DeepLossBound6415 x)
    (h2 : flatWronskianNative6412.Predicate21 x)
    (h3 : terminalSmall.Predicate0 x)
    (h4 : terminalSmall.Predicate1 x)
    (h5 : terminalSmall.Predicate10 x)
    (h6 : terminalSmall.Predicate11 x)
    (h7 : terminalSmall.Predicate13 x)
    (h8 : terminalSmall.Predicate14 x)
    (h9 : terminalSmall.Predicate15 x)
    (h10 : terminalSmall.Predicate16 x)
    (h11 : terminalSmall.Predicate24 x)
    (h12 : terminalSmall.Predicate3 x)
    (h13 : terminalSmall.Predicate33 x)
    (h14 : terminalSmall.Predicate34 x)
    (h15 : terminalSmall.Predicate5 x)
    (h16 : terminalSmall.Predicate6 x)
    (h17 : terminalSmall.Predicate9 x)
    (h18 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold DeepLossBound6415 at h1
  unfold flatWronskianNative6412.Predicate21 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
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
  unfold terminalSmall.Predicate6 at h16
  unfold terminalSmall.Predicate9 at h17
  unfold terminalTransportLoss.Predicate1352 at h18
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

private theorem cut34 (x : ℕ→ℚ)
    (h0 : Aux106 x)
    (h1 : flatWronskianNative6412.Predicate22 x)
    (h2 : terminalSmall.Predicate0 x)
    (h3 : terminalSmall.Predicate1 x)
    (h4 : terminalSmall.Predicate10 x)
    (h5 : terminalSmall.Predicate13 x)
    (h6 : terminalSmall.Predicate15 x)
    (h7 : terminalSmall.Predicate16 x)
    (h8 : terminalSmall.Predicate17 x)
    (h9 : terminalSmall.Predicate3 x)
    (h10 : terminalSmall.Predicate32 x)
    (h11 : terminalSmall.Predicate5 x)
    (h12 : terminalSmall.Predicate9 x)
    (h13 : terminalTransportLoss.Predicate1352 x)
    (h14 : terminalTransportLoss.Predicate26 x) : False := by
  unfold Aux106 at h0
  unfold flatWronskianNative6412.Predicate22 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate1 at h3
  unfold terminalSmall.Predicate10 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate17 at h8
  unfold terminalSmall.Predicate3 at h9
  unfold terminalSmall.Predicate32 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate9 at h12
  unfold terminalTransportLoss.Predicate1352 at h13
  unfold terminalTransportLoss.Predicate26 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private theorem cut35 (x : ℕ→ℚ)
    (h0 : Aux106 x)
    (h1 : DeepLossBound6415 x)
    (h2 : flatWronskianNative6412.Predicate22 x)
    (h3 : terminalSmall.Predicate0 x)
    (h4 : terminalSmall.Predicate1 x)
    (h5 : terminalSmall.Predicate10 x)
    (h6 : terminalSmall.Predicate11 x)
    (h7 : terminalSmall.Predicate13 x)
    (h8 : terminalSmall.Predicate14 x)
    (h9 : terminalSmall.Predicate15 x)
    (h10 : terminalSmall.Predicate16 x)
    (h11 : terminalSmall.Predicate20 x)
    (h12 : terminalSmall.Predicate3 x)
    (h13 : terminalSmall.Predicate33 x)
    (h14 : terminalSmall.Predicate34 x)
    (h15 : terminalSmall.Predicate5 x)
    (h16 : terminalSmall.Predicate6 x)
    (h17 : terminalSmall.Predicate9 x)
    (h18 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold DeepLossBound6415 at h1
  unfold flatWronskianNative6412.Predicate22 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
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
  unfold terminalSmall.Predicate6 at h16
  unfold terminalSmall.Predicate9 at h17
  unfold terminalTransportLoss.Predicate1352 at h18
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

private theorem cut36 (x : ℕ→ℚ)
    (h0 : Aux106 x)
    (h1 : DeepLossBound6415 x)
    (h2 : flatWronskianNative6412.Predicate22 x)
    (h3 : terminalSmall.Predicate0 x)
    (h4 : terminalSmall.Predicate1 x)
    (h5 : terminalSmall.Predicate12 x)
    (h6 : terminalSmall.Predicate13 x)
    (h7 : terminalSmall.Predicate16 x)
    (h8 : terminalSmall.Predicate17 x)
    (h9 : terminalSmall.Predicate20 x)
    (h10 : terminalSmall.Predicate21 x)
    (h11 : terminalSmall.Predicate3 x)
    (h12 : terminalSmall.Predicate35 x)
    (h13 : terminalSmall.Predicate5 x)
    (h14 : terminalSmall.Predicate6 x)
    (h15 : terminalSmall.Predicate8 x)
    (h16 : terminalSmall.Predicate9 x)
    (h17 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold DeepLossBound6415 at h1
  unfold flatWronskianNative6412.Predicate22 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
  unfold terminalSmall.Predicate12 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate17 at h8
  unfold terminalSmall.Predicate20 at h9
  unfold terminalSmall.Predicate21 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate35 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate6 at h14
  unfold terminalSmall.Predicate8 at h15
  unfold terminalSmall.Predicate9 at h16
  unfold terminalTransportLoss.Predicate1352 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

private theorem cut37 (x : ℕ→ℚ)
    (h0 : Aux106 x)
    (h1 : DeepLossBound6415 x)
    (h2 : flatWronskianNative6412.Predicate22 x)
    (h3 : terminalSmall.Predicate0 x)
    (h4 : terminalSmall.Predicate1 x)
    (h5 : terminalSmall.Predicate12 x)
    (h6 : terminalSmall.Predicate13 x)
    (h7 : terminalSmall.Predicate14 x)
    (h8 : terminalSmall.Predicate16 x)
    (h9 : terminalSmall.Predicate17 x)
    (h10 : terminalSmall.Predicate20 x)
    (h11 : terminalSmall.Predicate3 x)
    (h12 : terminalSmall.Predicate33 x)
    (h13 : terminalSmall.Predicate35 x)
    (h14 : terminalSmall.Predicate5 x)
    (h15 : terminalSmall.Predicate6 x)
    (h16 : terminalSmall.Predicate9 x)
    (h17 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold DeepLossBound6415 at h1
  unfold flatWronskianNative6412.Predicate22 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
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
  unfold terminalSmall.Predicate6 at h15
  unfold terminalSmall.Predicate9 at h16
  unfold terminalTransportLoss.Predicate1352 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

private theorem cut38 (x : ℕ→ℚ)
    (h0 : Aux106 x)
    (h1 : DeepLossBound6415 x)
    (h2 : flatWronskianNative6412.Predicate22 x)
    (h3 : terminalSmall.Predicate0 x)
    (h4 : terminalSmall.Predicate1 x)
    (h5 : terminalSmall.Predicate10 x)
    (h6 : terminalSmall.Predicate11 x)
    (h7 : terminalSmall.Predicate13 x)
    (h8 : terminalSmall.Predicate14 x)
    (h9 : terminalSmall.Predicate15 x)
    (h10 : terminalSmall.Predicate16 x)
    (h11 : terminalSmall.Predicate21 x)
    (h12 : terminalSmall.Predicate3 x)
    (h13 : terminalSmall.Predicate33 x)
    (h14 : terminalSmall.Predicate34 x)
    (h15 : terminalSmall.Predicate5 x)
    (h16 : terminalSmall.Predicate6 x)
    (h17 : terminalSmall.Predicate9 x)
    (h18 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold DeepLossBound6415 at h1
  unfold flatWronskianNative6412.Predicate22 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
  unfold terminalSmall.Predicate10 at h5
  unfold terminalSmall.Predicate11 at h6
  unfold terminalSmall.Predicate13 at h7
  unfold terminalSmall.Predicate14 at h8
  unfold terminalSmall.Predicate15 at h9
  unfold terminalSmall.Predicate16 at h10
  unfold terminalSmall.Predicate21 at h11
  unfold terminalSmall.Predicate3 at h12
  unfold terminalSmall.Predicate33 at h13
  unfold terminalSmall.Predicate34 at h14
  unfold terminalSmall.Predicate5 at h15
  unfold terminalSmall.Predicate6 at h16
  unfold terminalSmall.Predicate9 at h17
  unfold terminalTransportLoss.Predicate1352 at h18
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

private theorem cut39 (x : ℕ→ℚ)
    (h0 : Aux106 x)
    (h1 : DeepLossBound6415 x)
    (h2 : flatWronskianNative6412.Predicate22 x)
    (h3 : terminalSmall.Predicate0 x)
    (h4 : terminalSmall.Predicate1 x)
    (h5 : terminalSmall.Predicate10 x)
    (h6 : terminalSmall.Predicate11 x)
    (h7 : terminalSmall.Predicate12 x)
    (h8 : terminalSmall.Predicate13 x)
    (h9 : terminalSmall.Predicate14 x)
    (h10 : terminalSmall.Predicate16 x)
    (h11 : terminalSmall.Predicate24 x)
    (h12 : terminalSmall.Predicate3 x)
    (h13 : terminalSmall.Predicate33 x)
    (h14 : terminalSmall.Predicate35 x)
    (h15 : terminalSmall.Predicate5 x)
    (h16 : terminalSmall.Predicate6 x)
    (h17 : terminalSmall.Predicate9 x)
    (h18 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold DeepLossBound6415 at h1
  unfold flatWronskianNative6412.Predicate22 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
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
  unfold terminalSmall.Predicate6 at h16
  unfold terminalSmall.Predicate9 at h17
  unfold terminalTransportLoss.Predicate1352 at h18
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

private theorem cut40 (x : ℕ→ℚ)
    (h0 : Aux106 x)
    (h1 : DeepLossBound6415 x)
    (h2 : flatWronskianNative6412.Predicate22 x)
    (h3 : terminalSmall.Predicate0 x)
    (h4 : terminalSmall.Predicate1 x)
    (h5 : terminalSmall.Predicate10 x)
    (h6 : terminalSmall.Predicate11 x)
    (h7 : terminalSmall.Predicate13 x)
    (h8 : terminalSmall.Predicate14 x)
    (h9 : terminalSmall.Predicate15 x)
    (h10 : terminalSmall.Predicate16 x)
    (h11 : terminalSmall.Predicate24 x)
    (h12 : terminalSmall.Predicate3 x)
    (h13 : terminalSmall.Predicate33 x)
    (h14 : terminalSmall.Predicate34 x)
    (h15 : terminalSmall.Predicate5 x)
    (h16 : terminalSmall.Predicate6 x)
    (h17 : terminalSmall.Predicate9 x)
    (h18 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux106 at h0
  unfold DeepLossBound6415 at h1
  unfold flatWronskianNative6412.Predicate22 at h2
  unfold terminalSmall.Predicate0 at h3
  unfold terminalSmall.Predicate1 at h4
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
  unfold terminalSmall.Predicate6 at h16
  unfold terminalSmall.Predicate9 at h17
  unfold terminalTransportLoss.Predicate1352 at h18
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

theorem exclude (x : ℕ→ℚ) (z : TerminalComparisonRows x)
    (rd : terminalTransportLoss.Predicate17 x) (re : terminalTransportLoss.Predicate26 x)
    (rf : terminalTransportLoss.Predicate28 x) (rg : terminalTransportLoss.Predicate1350 x)
    (rh : terminalTransportLoss.Predicate1351 x) (ri : terminalTransportLoss.Predicate1352 x)
    (a100 : Aux100 x) (a101 : Aux101 x) (a106 : Aux106 x) (price : flatWronskianNative6412.PriceFailure x) (newLoss : DeepLossBound6415 x) : False := by
  rcases price with fp|fp|fp|fp|fp|fp <;> rcases z.first with f1|f1 <;> rcases z.fourth with f2|f2|f2 <;> rcases z.shifted with f3|f3 <;> rcases z.polar with f4|f4
  · exact cut0 x a100 fp z.base2 z.base4 z.base6 z.base7
  · exact cut0 x a100 fp z.base2 z.base4 z.base6 z.base7
  · exact cut0 x a100 fp z.base2 z.base4 z.base6 z.base7
  · exact cut0 x a100 fp z.base2 z.base4 z.base6 z.base7
  · exact cut0 x a100 fp z.base2 z.base4 z.base6 z.base7
  · exact cut0 x a100 fp z.base2 z.base4 z.base6 z.base7
  · exact cut0 x a100 fp z.base2 z.base4 z.base6 z.base7
  · exact cut0 x a100 fp z.base2 z.base4 z.base6 z.base7
  · exact cut0 x a100 fp z.base2 z.base4 z.base6 z.base7
  · exact cut0 x a100 fp z.base2 z.base4 z.base6 z.base7
  · exact cut0 x a100 fp z.base2 z.base4 z.base6 z.base7
  · exact cut0 x a100 fp z.base2 z.base4 z.base6 z.base7
  · exact cut0 x a100 fp z.base2 z.base4 z.base6 z.base7
  · exact cut0 x a100 fp z.base2 z.base4 z.base6 z.base7
  · exact cut0 x a100 fp z.base2 z.base4 z.base6 z.base7
  · exact cut0 x a100 fp z.base2 z.base4 z.base6 z.base7
  · exact cut0 x a100 fp z.base2 z.base4 z.base6 z.base7
  · exact cut0 x a100 fp z.base2 z.base4 z.base6 z.base7
  · exact cut0 x a100 fp z.base2 z.base4 z.base6 z.base7
  · exact cut0 x a100 fp z.base2 z.base4 z.base6 z.base7
  · exact cut0 x a100 fp z.base2 z.base4 z.base6 z.base7
  · exact cut0 x a100 fp z.base2 z.base4 z.base6 z.base7
  · exact cut0 x a100 fp z.base2 z.base4 z.base6 z.base7
  · exact cut0 x a100 fp z.base2 z.base4 z.base6 z.base7
  · exact cut1 x a100 fp z.base2 z.base4 z.base5 z.base6 z.base7
  · exact cut1 x a100 fp z.base2 z.base4 z.base5 z.base6 z.base7
  · exact cut1 x a100 fp z.base2 z.base4 z.base5 z.base6 z.base7
  · exact cut1 x a100 fp z.base2 z.base4 z.base5 z.base6 z.base7
  · exact cut2 x newLoss fp z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 f1 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9 rg ri
  · exact cut2 x newLoss fp z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 f1 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9 rg ri
  · exact cut3 x newLoss fp z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 f1 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9 rg ri
  · exact cut2 x newLoss fp z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 f1 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9 rg ri
  · exact cut3 x newLoss fp z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 f1 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9 rg ri
  · exact cut4 x newLoss fp z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 f1 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9 rg rh
  · exact cut2 x newLoss fp z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 f1 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9 rg ri
  · exact cut3 x newLoss fp z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 f1 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9 rg ri
  · exact cut5 x newLoss fp z.base10 z.base11 z.base13 z.base14 z.base15 z.base2 f1 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9 rg ri
  · exact cut6 x newLoss fp z.base10 z.base14 z.base15 z.base17 z.base2 f2 z.base4 z.base5 z.base6 z.base7 z.base9 rg ri
  · exact cut7 x newLoss fp z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 f1 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9 rg ri
  · exact cut8 x newLoss fp z.base1 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 f1 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9 ri
  · exact cut5 x newLoss fp z.base10 z.base11 z.base13 z.base14 z.base15 z.base2 f1 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9 rg ri
  · exact cut7 x newLoss fp z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 f1 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9 rg ri
  · exact cut5 x newLoss fp z.base10 z.base11 z.base13 z.base14 z.base15 z.base2 f1 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9 rg ri
  · exact cut7 x newLoss fp z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 f1 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9 rg ri
  · exact cut5 x newLoss fp z.base10 z.base11 z.base13 z.base14 z.base15 z.base2 f1 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9 rg ri
  · exact cut7 x newLoss fp z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 f1 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9 rg ri
  · exact cut9 x newLoss fp z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 f1 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9 rg rh
  · exact cut9 x newLoss fp z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 f1 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9 rg rh
  · exact cut10 x a106 newLoss fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base6 z.base9 ri
  · exact cut10 x a106 newLoss fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base6 z.base9 ri
  · exact cut11 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut12 x a106 newLoss fp z.base0 z.base1 z.base12 z.base13 z.base16 z.base17 f1 f2 z.base3 f4 z.base5 z.base6 z.base8 z.base9 ri
  · exact cut10 x a106 newLoss fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base6 z.base9 ri
  · exact cut10 x a106 newLoss fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base6 z.base9 ri
  · exact cut11 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut13 x a106 newLoss fp z.base0 z.base1 z.base12 z.base13 z.base14 z.base16 z.base17 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut10 x a106 newLoss fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base6 z.base9 ri
  · exact cut10 x a106 newLoss fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base6 z.base9 ri
  · exact cut14 x a106 fp z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 f1 z.base3 f3 f4 z.base5 z.base9 ri re
  · exact cut13 x a106 newLoss fp z.base0 z.base1 z.base12 z.base13 z.base14 z.base16 z.base17 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut10 x a106 newLoss fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base6 z.base9 ri
  · exact cut10 x a106 newLoss fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base6 z.base9 ri
  · exact cut15 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 f2 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut16 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut10 x a106 newLoss fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base6 z.base9 ri
  · exact cut10 x a106 newLoss fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base6 z.base9 ri
  · exact cut17 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut16 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut10 x a106 newLoss fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base6 z.base9 ri
  · exact cut10 x a106 newLoss fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base6 z.base9 ri
  · exact cut17 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut16 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut18 x a106 fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base9 ri re
  · exact cut18 x a106 fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base9 ri re
  · exact cut19 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut20 x a106 newLoss fp z.base0 z.base1 z.base12 z.base13 z.base16 z.base17 f1 f2 z.base3 f4 z.base5 z.base6 z.base8 z.base9 ri
  · exact cut21 x a106 newLoss fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base6 z.base9 ri
  · exact cut21 x a106 newLoss fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base6 z.base9 ri
  · exact cut22 x a106 fp z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 f1 z.base3 f3 f4 z.base5 z.base9 ri re
  · exact cut23 x a106 newLoss fp z.base0 z.base1 z.base12 z.base13 z.base14 z.base16 z.base17 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut21 x a106 newLoss fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base6 z.base9 ri
  · exact cut21 x a106 newLoss fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base6 z.base9 ri
  · exact cut22 x a106 fp z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 f1 z.base3 f3 f4 z.base5 z.base9 ri re
  · exact cut23 x a106 newLoss fp z.base0 z.base1 z.base12 z.base13 z.base14 z.base16 z.base17 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut21 x a106 newLoss fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base6 z.base9 ri
  · exact cut21 x a106 newLoss fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base6 z.base9 ri
  · exact cut24 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut25 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base16 f1 z.base3 f3 f4 z.base5 z.base6 z.base8 z.base9 ri
  · exact cut21 x a106 newLoss fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base6 z.base9 ri
  · exact cut21 x a106 newLoss fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base6 z.base9 ri
  · exact cut24 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut25 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base16 f1 z.base3 f3 f4 z.base5 z.base6 z.base8 z.base9 ri
  · exact cut21 x a106 newLoss fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base6 z.base9 ri
  · exact cut21 x a106 newLoss fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base6 z.base9 ri
  · exact cut24 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut25 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base16 f1 z.base3 f3 f4 z.base5 z.base6 z.base8 z.base9 ri
  · exact cut26 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 f3 z.base5 z.base6 z.base8 z.base9 ri
  · exact cut26 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 f3 z.base5 z.base6 z.base8 z.base9 ri
  · exact cut27 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut28 x a106 newLoss fp z.base0 z.base1 z.base12 z.base13 z.base16 z.base17 f1 f2 z.base3 f4 z.base5 z.base6 z.base8 z.base9 ri
  · exact cut26 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 f3 z.base5 z.base6 z.base8 z.base9 ri
  · exact cut26 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 f3 z.base5 z.base6 z.base8 z.base9 ri
  · exact cut27 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut29 x a106 newLoss fp z.base0 z.base1 z.base12 z.base13 z.base14 z.base16 z.base17 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut26 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 f3 z.base5 z.base6 z.base8 z.base9 ri
  · exact cut26 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 f3 z.base5 z.base6 z.base8 z.base9 ri
  · exact cut27 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut29 x a106 newLoss fp z.base0 z.base1 z.base12 z.base13 z.base14 z.base16 z.base17 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut30 x a106 newLoss fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base6 z.base9 ri
  · exact cut30 x a106 newLoss fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base6 z.base9 ri
  · exact cut31 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 f2 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut32 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut30 x a106 newLoss fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base6 z.base9 ri
  · exact cut30 x a106 newLoss fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base6 z.base9 ri
  · exact cut33 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut32 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut30 x a106 newLoss fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base6 z.base9 ri
  · exact cut30 x a106 newLoss fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base6 z.base9 ri
  · exact cut33 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut32 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut34 x a106 fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base9 ri re
  · exact cut34 x a106 fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base9 ri re
  · exact cut35 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut36 x a106 newLoss fp z.base0 z.base1 z.base12 z.base13 z.base16 z.base17 f1 f2 z.base3 f4 z.base5 z.base6 z.base8 z.base9 ri
  · exact cut34 x a106 fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base9 ri re
  · exact cut34 x a106 fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base9 ri re
  · exact cut35 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut37 x a106 newLoss fp z.base0 z.base1 z.base12 z.base13 z.base14 z.base16 z.base17 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut34 x a106 fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base9 ri re
  · exact cut34 x a106 fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base9 ri re
  · exact cut35 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut37 x a106 newLoss fp z.base0 z.base1 z.base12 z.base13 z.base14 z.base16 z.base17 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut34 x a106 fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base9 ri re
  · exact cut34 x a106 fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base9 ri re
  · exact cut38 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 f2 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut39 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut34 x a106 fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base9 ri re
  · exact cut34 x a106 fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base9 ri re
  · exact cut40 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut39 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut34 x a106 fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base9 ri re
  · exact cut34 x a106 fp z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 f3 z.base5 z.base9 ri re
  · exact cut40 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri
  · exact cut39 x a106 newLoss fp z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 f1 z.base3 f3 f4 z.base5 z.base6 z.base9 ri

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.transportLossCutsNative6412
