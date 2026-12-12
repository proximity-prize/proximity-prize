import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaTerminalPhysical
import ProximityPrize.SubmissionBinaryLower.BetaKernelTerminalTransportLossRows
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.transportLossCutsNative6412
def Aux100 (x : ℕ→ℚ) : Prop := 0≤x 1
def Aux101 (x : ℕ→ℚ) : Prop := x 2≤5540540
def Aux106 (x : ℕ→ℚ) : Prop := x 2≤5518542+2*x 6
private theorem cut0 (x : ℕ→ℚ) (h0 : Aux100 x) (h1 : terminalSmall.Predicate19 x) (h2 : terminalSmall.Predicate2 x) (h3 : terminalSmall.Predicate4 x) (h4 : terminalSmall.Predicate6 x) (h5 : terminalSmall.Predicate7 x) : False := by
  unfold Aux100 at h0
  unfold terminalSmall.Predicate19 at h1
  unfold terminalSmall.Predicate2 at h2
  unfold terminalSmall.Predicate4 at h3
  unfold terminalSmall.Predicate6 at h4
  unfold terminalSmall.Predicate7 at h5
  linarith only [h0, h1, h2, h3, h4, h5]
private theorem cut1 (x : ℕ→ℚ) (h0 : Aux100 x) (h1 : terminalSmall.Predicate2 x) (h2 : terminalSmall.Predicate25 x) (h3 : terminalSmall.Predicate4 x) (h4 : terminalSmall.Predicate5 x) (h5 : terminalSmall.Predicate6 x) (h6 : terminalSmall.Predicate7 x) : False := by
  unfold Aux100 at h0
  unfold terminalSmall.Predicate2 at h1
  unfold terminalSmall.Predicate25 at h2
  unfold terminalSmall.Predicate4 at h3
  unfold terminalSmall.Predicate5 at h4
  unfold terminalSmall.Predicate6 at h5
  unfold terminalSmall.Predicate7 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]
private theorem cut2 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate13 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate20 x) (h10 : terminalSmall.Predicate26 x) (h11 : terminalSmall.Predicate4 x) (h12 : terminalSmall.Predicate5 x) (h13 : terminalSmall.Predicate8 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate26 x) : False := by
  unfold flatWronskianNative6412.Predicate13 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate20 at h9
  unfold terminalSmall.Predicate26 at h10
  unfold terminalSmall.Predicate4 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate8 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate26 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem cut3 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate13 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate14 x) (h4 : terminalSmall.Predicate15 x) (h5 : terminalSmall.Predicate17 x) (h6 : terminalSmall.Predicate2 x) (h7 : terminalSmall.Predicate21 x) (h8 : terminalSmall.Predicate27 x) (h9 : terminalSmall.Predicate4 x) (h10 : terminalSmall.Predicate5 x) (h11 : terminalSmall.Predicate9 x) (h12 : terminalTransportLoss.Predicate1352 x) (h13 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate13 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate14 at h3
  unfold terminalSmall.Predicate15 at h4
  unfold terminalSmall.Predicate17 at h5
  unfold terminalSmall.Predicate2 at h6
  unfold terminalSmall.Predicate21 at h7
  unfold terminalSmall.Predicate27 at h8
  unfold terminalSmall.Predicate4 at h9
  unfold terminalSmall.Predicate5 at h10
  unfold terminalSmall.Predicate9 at h11
  unfold terminalTransportLoss.Predicate1352 at h12
  unfold terminalTransportLoss.Predicate28 at h13
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
private theorem cut4 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate13 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate14 x) (h6 : terminalSmall.Predicate15 x) (h7 : terminalSmall.Predicate2 x) (h8 : terminalSmall.Predicate20 x) (h9 : terminalSmall.Predicate28 x) (h10 : terminalSmall.Predicate32 x) (h11 : terminalSmall.Predicate34 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate8 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate17 x) : False := by
  unfold flatWronskianNative6412.Predicate13 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate14 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate2 at h7
  unfold terminalSmall.Predicate20 at h8
  unfold terminalSmall.Predicate28 at h9
  unfold terminalSmall.Predicate32 at h10
  unfold terminalSmall.Predicate34 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate8 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate17 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut5 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate13 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate14 x) (h4 : terminalSmall.Predicate15 x) (h5 : terminalSmall.Predicate17 x) (h6 : terminalSmall.Predicate2 x) (h7 : terminalSmall.Predicate21 x) (h8 : terminalSmall.Predicate29 x) (h9 : terminalSmall.Predicate4 x) (h10 : terminalSmall.Predicate5 x) (h11 : terminalSmall.Predicate9 x) (h12 : terminalTransportLoss.Predicate1352 x) (h13 : terminalTransportLoss.Predicate26 x) : False := by
  unfold flatWronskianNative6412.Predicate13 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate14 at h3
  unfold terminalSmall.Predicate15 at h4
  unfold terminalSmall.Predicate17 at h5
  unfold terminalSmall.Predicate2 at h6
  unfold terminalSmall.Predicate21 at h7
  unfold terminalSmall.Predicate29 at h8
  unfold terminalSmall.Predicate4 at h9
  unfold terminalSmall.Predicate5 at h10
  unfold terminalSmall.Predicate9 at h11
  unfold terminalTransportLoss.Predicate1352 at h12
  unfold terminalTransportLoss.Predicate26 at h13
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
private theorem cut6 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate13 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate15 x) (h6 : terminalSmall.Predicate16 x) (h7 : terminalSmall.Predicate2 x) (h8 : terminalSmall.Predicate28 x) (h9 : terminalSmall.Predicate32 x) (h10 : terminalSmall.Predicate4 x) (h11 : terminalSmall.Predicate5 x) (h12 : terminalSmall.Predicate8 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate1352 x) : False := by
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
private theorem cut7 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate13 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate20 x) (h10 : terminalSmall.Predicate28 x) (h11 : terminalSmall.Predicate4 x) (h12 : terminalSmall.Predicate5 x) (h13 : terminalSmall.Predicate8 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate26 x) : False := by
  unfold flatWronskianNative6412.Predicate13 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate20 at h9
  unfold terminalSmall.Predicate28 at h10
  unfold terminalSmall.Predicate4 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate8 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate26 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem cut8 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate13 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate15 x) (h6 : terminalSmall.Predicate16 x) (h7 : terminalSmall.Predicate2 x) (h8 : terminalSmall.Predicate27 x) (h9 : terminalSmall.Predicate32 x) (h10 : terminalSmall.Predicate4 x) (h11 : terminalSmall.Predicate5 x) (h12 : terminalSmall.Predicate8 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold flatWronskianNative6412.Predicate13 at h0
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
private theorem cut9 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate13 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate14 x) (h6 : terminalSmall.Predicate15 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate22 x) (h10 : terminalSmall.Predicate29 x) (h11 : terminalSmall.Predicate32 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate17 x) (h16 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate13 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate14 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate22 at h9
  unfold terminalSmall.Predicate29 at h10
  unfold terminalSmall.Predicate32 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate17 at h15
  unfold terminalTransportLoss.Predicate28 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem cut10 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate13 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate20 x) (h10 : terminalSmall.Predicate27 x) (h11 : terminalSmall.Predicate4 x) (h12 : terminalSmall.Predicate5 x) (h13 : terminalSmall.Predicate8 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate26 x) : False := by
  unfold flatWronskianNative6412.Predicate13 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate20 at h9
  unfold terminalSmall.Predicate27 at h10
  unfold terminalSmall.Predicate4 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate8 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate26 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem cut11 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate13 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate14 x) (h4 : terminalSmall.Predicate15 x) (h5 : terminalSmall.Predicate16 x) (h6 : terminalSmall.Predicate17 x) (h7 : terminalSmall.Predicate2 x) (h8 : terminalSmall.Predicate20 x) (h9 : terminalSmall.Predicate29 x) (h10 : terminalSmall.Predicate34 x) (h11 : terminalSmall.Predicate4 x) (h12 : terminalSmall.Predicate5 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate1352 x) (h15 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate13 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate14 at h3
  unfold terminalSmall.Predicate15 at h4
  unfold terminalSmall.Predicate16 at h5
  unfold terminalSmall.Predicate17 at h6
  unfold terminalSmall.Predicate2 at h7
  unfold terminalSmall.Predicate20 at h8
  unfold terminalSmall.Predicate29 at h9
  unfold terminalSmall.Predicate34 at h10
  unfold terminalSmall.Predicate4 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate1352 at h14
  unfold terminalTransportLoss.Predicate28 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem cut12 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate13 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate2 x) (h10 : terminalSmall.Predicate20 x) (h11 : terminalSmall.Predicate29 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate4 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate26 x) : False := by
  unfold flatWronskianNative6412.Predicate13 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate2 at h9
  unfold terminalSmall.Predicate20 at h10
  unfold terminalSmall.Predicate29 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate4 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate26 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut13 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate13 x) (h1 : terminalSmall.Predicate10 x) (h2 : terminalSmall.Predicate11 x) (h3 : terminalSmall.Predicate13 x) (h4 : terminalSmall.Predicate15 x) (h5 : terminalSmall.Predicate16 x) (h6 : terminalSmall.Predicate2 x) (h7 : terminalSmall.Predicate29 x) (h8 : terminalSmall.Predicate32 x) (h9 : terminalSmall.Predicate4 x) (h10 : terminalSmall.Predicate5 x) (h11 : terminalSmall.Predicate6 x) (h12 : terminalSmall.Predicate7 x) (h13 : terminalSmall.Predicate8 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold flatWronskianNative6412.Predicate13 at h0
  unfold terminalSmall.Predicate10 at h1
  unfold terminalSmall.Predicate11 at h2
  unfold terminalSmall.Predicate13 at h3
  unfold terminalSmall.Predicate15 at h4
  unfold terminalSmall.Predicate16 at h5
  unfold terminalSmall.Predicate2 at h6
  unfold terminalSmall.Predicate29 at h7
  unfold terminalSmall.Predicate32 at h8
  unfold terminalSmall.Predicate4 at h9
  unfold terminalSmall.Predicate5 at h10
  unfold terminalSmall.Predicate6 at h11
  unfold terminalSmall.Predicate7 at h12
  unfold terminalSmall.Predicate8 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem cut14 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate13 x) (h1 : terminalSmall.Predicate10 x) (h2 : terminalSmall.Predicate11 x) (h3 : terminalSmall.Predicate13 x) (h4 : terminalSmall.Predicate15 x) (h5 : terminalSmall.Predicate16 x) (h6 : terminalSmall.Predicate2 x) (h7 : terminalSmall.Predicate26 x) (h8 : terminalSmall.Predicate32 x) (h9 : terminalSmall.Predicate4 x) (h10 : terminalSmall.Predicate5 x) (h11 : terminalSmall.Predicate6 x) (h12 : terminalSmall.Predicate7 x) (h13 : terminalSmall.Predicate8 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold flatWronskianNative6412.Predicate13 at h0
  unfold terminalSmall.Predicate10 at h1
  unfold terminalSmall.Predicate11 at h2
  unfold terminalSmall.Predicate13 at h3
  unfold terminalSmall.Predicate15 at h4
  unfold terminalSmall.Predicate16 at h5
  unfold terminalSmall.Predicate2 at h6
  unfold terminalSmall.Predicate26 at h7
  unfold terminalSmall.Predicate32 at h8
  unfold terminalSmall.Predicate4 at h9
  unfold terminalSmall.Predicate5 at h10
  unfold terminalSmall.Predicate6 at h11
  unfold terminalSmall.Predicate7 at h12
  unfold terminalSmall.Predicate8 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem cut15 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate13 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate14 x) (h6 : terminalSmall.Predicate15 x) (h7 : terminalSmall.Predicate2 x) (h8 : terminalSmall.Predicate24 x) (h9 : terminalSmall.Predicate26 x) (h10 : terminalSmall.Predicate4 x) (h11 : terminalSmall.Predicate5 x) (h12 : terminalSmall.Predicate8 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate26 x) : False := by
  unfold flatWronskianNative6412.Predicate13 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate14 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate2 at h7
  unfold terminalSmall.Predicate24 at h8
  unfold terminalSmall.Predicate26 at h9
  unfold terminalSmall.Predicate4 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate8 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate26 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem cut16 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate13 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate14 x) (h4 : terminalSmall.Predicate15 x) (h5 : terminalSmall.Predicate17 x) (h6 : terminalSmall.Predicate2 x) (h7 : terminalSmall.Predicate21 x) (h8 : terminalSmall.Predicate28 x) (h9 : terminalSmall.Predicate4 x) (h10 : terminalSmall.Predicate5 x) (h11 : terminalSmall.Predicate9 x) (h12 : terminalTransportLoss.Predicate1352 x) (h13 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate13 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate14 at h3
  unfold terminalSmall.Predicate15 at h4
  unfold terminalSmall.Predicate17 at h5
  unfold terminalSmall.Predicate2 at h6
  unfold terminalSmall.Predicate21 at h7
  unfold terminalSmall.Predicate28 at h8
  unfold terminalSmall.Predicate4 at h9
  unfold terminalSmall.Predicate5 at h10
  unfold terminalSmall.Predicate9 at h11
  unfold terminalTransportLoss.Predicate1352 at h12
  unfold terminalTransportLoss.Predicate28 at h13
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
private theorem cut17 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate13 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate14 x) (h6 : terminalSmall.Predicate15 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate27 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate34 x) (h13 : terminalSmall.Predicate4 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate26 x) : False := by
  unfold flatWronskianNative6412.Predicate13 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate14 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate27 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate34 at h12
  unfold terminalSmall.Predicate4 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate26 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut18 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate13 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate13 x) (h4 : terminalSmall.Predicate14 x) (h5 : terminalSmall.Predicate15 x) (h6 : terminalSmall.Predicate17 x) (h7 : terminalSmall.Predicate2 x) (h8 : terminalSmall.Predicate22 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate28 x) (h11 : terminalSmall.Predicate4 x) (h12 : terminalSmall.Predicate5 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate1352 x) (h15 : terminalTransportLoss.Predicate26 x) : False := by
  unfold flatWronskianNative6412.Predicate13 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate13 at h3
  unfold terminalSmall.Predicate14 at h4
  unfold terminalSmall.Predicate15 at h5
  unfold terminalSmall.Predicate17 at h6
  unfold terminalSmall.Predicate2 at h7
  unfold terminalSmall.Predicate22 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate28 at h10
  unfold terminalSmall.Predicate4 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate1352 at h14
  unfold terminalTransportLoss.Predicate26 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem cut19 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate13 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate14 x) (h5 : terminalSmall.Predicate15 x) (h6 : terminalSmall.Predicate2 x) (h7 : terminalSmall.Predicate22 x) (h8 : terminalSmall.Predicate29 x) (h9 : terminalSmall.Predicate33 x) (h10 : terminalSmall.Predicate34 x) (h11 : terminalSmall.Predicate4 x) (h12 : terminalSmall.Predicate5 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate1352 x) (h15 : terminalTransportLoss.Predicate17 x) : False := by
  unfold flatWronskianNative6412.Predicate13 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate14 at h4
  unfold terminalSmall.Predicate15 at h5
  unfold terminalSmall.Predicate2 at h6
  unfold terminalSmall.Predicate22 at h7
  unfold terminalSmall.Predicate29 at h8
  unfold terminalSmall.Predicate33 at h9
  unfold terminalSmall.Predicate34 at h10
  unfold terminalSmall.Predicate4 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate1352 at h14
  unfold terminalTransportLoss.Predicate17 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem cut20 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate13 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate14 x) (h6 : terminalSmall.Predicate15 x) (h7 : terminalSmall.Predicate2 x) (h8 : terminalSmall.Predicate24 x) (h9 : terminalSmall.Predicate27 x) (h10 : terminalSmall.Predicate4 x) (h11 : terminalSmall.Predicate5 x) (h12 : terminalSmall.Predicate8 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate26 x) : False := by
  unfold flatWronskianNative6412.Predicate13 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate14 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate2 at h7
  unfold terminalSmall.Predicate24 at h8
  unfold terminalSmall.Predicate27 at h9
  unfold terminalSmall.Predicate4 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate8 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate26 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem cut21 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate13 x) (h1 : terminalSmall.Predicate10 x) (h2 : terminalSmall.Predicate11 x) (h3 : terminalSmall.Predicate12 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate14 x) (h6 : terminalSmall.Predicate15 x) (h7 : terminalSmall.Predicate2 x) (h8 : terminalSmall.Predicate24 x) (h9 : terminalSmall.Predicate29 x) (h10 : terminalSmall.Predicate33 x) (h11 : terminalSmall.Predicate4 x) (h12 : terminalSmall.Predicate5 x) (h13 : terminalSmall.Predicate6 x) (h14 : terminalSmall.Predicate7 x) (h15 : terminalSmall.Predicate8 x) (h16 : terminalSmall.Predicate9 x) (h17 : terminalTransportLoss.Predicate17 x) (h18 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate13 at h0
  unfold terminalSmall.Predicate10 at h1
  unfold terminalSmall.Predicate11 at h2
  unfold terminalSmall.Predicate12 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate14 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate2 at h7
  unfold terminalSmall.Predicate24 at h8
  unfold terminalSmall.Predicate29 at h9
  unfold terminalSmall.Predicate33 at h10
  unfold terminalSmall.Predicate4 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate6 at h13
  unfold terminalSmall.Predicate7 at h14
  unfold terminalSmall.Predicate8 at h15
  unfold terminalSmall.Predicate9 at h16
  unfold terminalTransportLoss.Predicate17 at h17
  unfold terminalTransportLoss.Predicate28 at h18
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private theorem cut22 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate13 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate14 x) (h6 : terminalSmall.Predicate15 x) (h7 : terminalSmall.Predicate2 x) (h8 : terminalSmall.Predicate24 x) (h9 : terminalSmall.Predicate28 x) (h10 : terminalSmall.Predicate4 x) (h11 : terminalSmall.Predicate5 x) (h12 : terminalSmall.Predicate8 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate26 x) : False := by
  unfold flatWronskianNative6412.Predicate13 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate14 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate2 at h7
  unfold terminalSmall.Predicate24 at h8
  unfold terminalSmall.Predicate28 at h9
  unfold terminalSmall.Predicate4 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate8 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate26 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem cut23 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate18 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate15 x) (h6 : terminalSmall.Predicate16 x) (h7 : terminalSmall.Predicate2 x) (h8 : terminalSmall.Predicate26 x) (h9 : terminalSmall.Predicate32 x) (h10 : terminalSmall.Predicate4 x) (h11 : terminalSmall.Predicate5 x) (h12 : terminalSmall.Predicate8 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate1352 x) : False := by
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
private theorem cut24 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate18 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate15 x) (h6 : terminalSmall.Predicate16 x) (h7 : terminalSmall.Predicate2 x) (h8 : terminalSmall.Predicate27 x) (h9 : terminalSmall.Predicate32 x) (h10 : terminalSmall.Predicate4 x) (h11 : terminalSmall.Predicate5 x) (h12 : terminalSmall.Predicate8 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate1352 x) : False := by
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
private theorem cut25 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate18 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate15 x) (h6 : terminalSmall.Predicate16 x) (h7 : terminalSmall.Predicate2 x) (h8 : terminalSmall.Predicate28 x) (h9 : terminalSmall.Predicate32 x) (h10 : terminalSmall.Predicate4 x) (h11 : terminalSmall.Predicate5 x) (h12 : terminalSmall.Predicate8 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate1352 x) : False := by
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
private theorem cut26 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate18 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate15 x) (h6 : terminalSmall.Predicate16 x) (h7 : terminalSmall.Predicate2 x) (h8 : terminalSmall.Predicate29 x) (h9 : terminalSmall.Predicate32 x) (h10 : terminalSmall.Predicate4 x) (h11 : terminalSmall.Predicate5 x) (h12 : terminalSmall.Predicate8 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold flatWronskianNative6412.Predicate18 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate15 at h5
  unfold terminalSmall.Predicate16 at h6
  unfold terminalSmall.Predicate2 at h7
  unfold terminalSmall.Predicate29 at h8
  unfold terminalSmall.Predicate32 at h9
  unfold terminalSmall.Predicate4 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate8 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate1352 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem cut27 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate18 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate14 x) (h5 : terminalSmall.Predicate15 x) (h6 : terminalSmall.Predicate16 x) (h7 : terminalSmall.Predicate2 x) (h8 : terminalSmall.Predicate20 x) (h9 : terminalSmall.Predicate26 x) (h10 : terminalSmall.Predicate34 x) (h11 : terminalSmall.Predicate4 x) (h12 : terminalSmall.Predicate5 x) (h13 : terminalSmall.Predicate8 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) (h16 : terminalTransportLoss.Predicate26 x) : False := by
  unfold flatWronskianNative6412.Predicate18 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate14 at h4
  unfold terminalSmall.Predicate15 at h5
  unfold terminalSmall.Predicate16 at h6
  unfold terminalSmall.Predicate2 at h7
  unfold terminalSmall.Predicate20 at h8
  unfold terminalSmall.Predicate26 at h9
  unfold terminalSmall.Predicate34 at h10
  unfold terminalSmall.Predicate4 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate8 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  unfold terminalTransportLoss.Predicate26 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem cut28 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate18 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate14 x) (h4 : terminalSmall.Predicate15 x) (h5 : terminalSmall.Predicate17 x) (h6 : terminalSmall.Predicate2 x) (h7 : terminalSmall.Predicate21 x) (h8 : terminalSmall.Predicate27 x) (h9 : terminalSmall.Predicate4 x) (h10 : terminalSmall.Predicate5 x) (h11 : terminalSmall.Predicate9 x) (h12 : terminalTransportLoss.Predicate1352 x) (h13 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate18 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate14 at h3
  unfold terminalSmall.Predicate15 at h4
  unfold terminalSmall.Predicate17 at h5
  unfold terminalSmall.Predicate2 at h6
  unfold terminalSmall.Predicate21 at h7
  unfold terminalSmall.Predicate27 at h8
  unfold terminalSmall.Predicate4 at h9
  unfold terminalSmall.Predicate5 at h10
  unfold terminalSmall.Predicate9 at h11
  unfold terminalTransportLoss.Predicate1352 at h12
  unfold terminalTransportLoss.Predicate28 at h13
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
private theorem cut29 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate18 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate14 x) (h4 : terminalSmall.Predicate15 x) (h5 : terminalSmall.Predicate17 x) (h6 : terminalSmall.Predicate2 x) (h7 : terminalSmall.Predicate21 x) (h8 : terminalSmall.Predicate28 x) (h9 : terminalSmall.Predicate4 x) (h10 : terminalSmall.Predicate5 x) (h11 : terminalSmall.Predicate9 x) (h12 : terminalTransportLoss.Predicate1352 x) (h13 : terminalTransportLoss.Predicate26 x) : False := by
  unfold flatWronskianNative6412.Predicate18 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate14 at h3
  unfold terminalSmall.Predicate15 at h4
  unfold terminalSmall.Predicate17 at h5
  unfold terminalSmall.Predicate2 at h6
  unfold terminalSmall.Predicate21 at h7
  unfold terminalSmall.Predicate28 at h8
  unfold terminalSmall.Predicate4 at h9
  unfold terminalSmall.Predicate5 at h10
  unfold terminalSmall.Predicate9 at h11
  unfold terminalTransportLoss.Predicate1352 at h12
  unfold terminalTransportLoss.Predicate26 at h13
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
private theorem cut30 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate18 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate14 x) (h5 : terminalSmall.Predicate15 x) (h6 : terminalSmall.Predicate17 x) (h7 : terminalSmall.Predicate2 x) (h8 : terminalSmall.Predicate21 x) (h9 : terminalSmall.Predicate29 x) (h10 : terminalSmall.Predicate4 x) (h11 : terminalSmall.Predicate5 x) (h12 : terminalSmall.Predicate8 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate18 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate14 at h4
  unfold terminalSmall.Predicate15 at h5
  unfold terminalSmall.Predicate17 at h6
  unfold terminalSmall.Predicate2 at h7
  unfold terminalSmall.Predicate21 at h8
  unfold terminalSmall.Predicate29 at h9
  unfold terminalSmall.Predicate4 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate8 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate28 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem cut31 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate18 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate20 x) (h10 : terminalSmall.Predicate26 x) (h11 : terminalSmall.Predicate4 x) (h12 : terminalSmall.Predicate5 x) (h13 : terminalSmall.Predicate8 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate26 x) : False := by
  unfold flatWronskianNative6412.Predicate18 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate20 at h9
  unfold terminalSmall.Predicate26 at h10
  unfold terminalSmall.Predicate4 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate8 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate26 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem cut32 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate18 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate14 x) (h5 : terminalSmall.Predicate15 x) (h6 : terminalSmall.Predicate16 x) (h7 : terminalSmall.Predicate2 x) (h8 : terminalSmall.Predicate20 x) (h9 : terminalSmall.Predicate22 x) (h10 : terminalSmall.Predicate27 x) (h11 : terminalSmall.Predicate34 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1350 x) (h16 : terminalTransportLoss.Predicate26 x) : False := by
  unfold flatWronskianNative6412.Predicate18 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate14 at h4
  unfold terminalSmall.Predicate15 at h5
  unfold terminalSmall.Predicate16 at h6
  unfold terminalSmall.Predicate2 at h7
  unfold terminalSmall.Predicate20 at h8
  unfold terminalSmall.Predicate22 at h9
  unfold terminalSmall.Predicate27 at h10
  unfold terminalSmall.Predicate34 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1350 at h15
  unfold terminalTransportLoss.Predicate26 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem cut33 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate18 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate14 x) (h4 : terminalSmall.Predicate15 x) (h5 : terminalSmall.Predicate16 x) (h6 : terminalSmall.Predicate17 x) (h7 : terminalSmall.Predicate2 x) (h8 : terminalSmall.Predicate20 x) (h9 : terminalSmall.Predicate28 x) (h10 : terminalSmall.Predicate34 x) (h11 : terminalSmall.Predicate4 x) (h12 : terminalSmall.Predicate5 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate1352 x) (h15 : terminalTransportLoss.Predicate26 x) : False := by
  unfold flatWronskianNative6412.Predicate18 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate14 at h3
  unfold terminalSmall.Predicate15 at h4
  unfold terminalSmall.Predicate16 at h5
  unfold terminalSmall.Predicate17 at h6
  unfold terminalSmall.Predicate2 at h7
  unfold terminalSmall.Predicate20 at h8
  unfold terminalSmall.Predicate28 at h9
  unfold terminalSmall.Predicate34 at h10
  unfold terminalSmall.Predicate4 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate1352 at h14
  unfold terminalTransportLoss.Predicate26 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem cut34 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate18 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate14 x) (h5 : terminalSmall.Predicate15 x) (h6 : terminalSmall.Predicate2 x) (h7 : terminalSmall.Predicate22 x) (h8 : terminalSmall.Predicate29 x) (h9 : terminalSmall.Predicate33 x) (h10 : terminalSmall.Predicate34 x) (h11 : terminalSmall.Predicate4 x) (h12 : terminalSmall.Predicate5 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate1352 x) (h15 : terminalTransportLoss.Predicate17 x) : False := by
  unfold flatWronskianNative6412.Predicate18 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate14 at h4
  unfold terminalSmall.Predicate15 at h5
  unfold terminalSmall.Predicate2 at h6
  unfold terminalSmall.Predicate22 at h7
  unfold terminalSmall.Predicate29 at h8
  unfold terminalSmall.Predicate33 at h9
  unfold terminalSmall.Predicate34 at h10
  unfold terminalSmall.Predicate4 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate1352 at h14
  unfold terminalTransportLoss.Predicate17 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem cut35 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate18 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate20 x) (h10 : terminalSmall.Predicate27 x) (h11 : terminalSmall.Predicate4 x) (h12 : terminalSmall.Predicate5 x) (h13 : terminalSmall.Predicate8 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate26 x) : False := by
  unfold flatWronskianNative6412.Predicate18 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate20 at h9
  unfold terminalSmall.Predicate27 at h10
  unfold terminalSmall.Predicate4 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate8 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate26 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem cut36 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate18 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate12 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate14 x) (h6 : terminalSmall.Predicate15 x) (h7 : terminalSmall.Predicate17 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate20 x) (h10 : terminalSmall.Predicate28 x) (h11 : terminalSmall.Predicate4 x) (h12 : terminalSmall.Predicate5 x) (h13 : terminalSmall.Predicate8 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) (h16 : terminalTransportLoss.Predicate28 x) : False := by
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
  unfold terminalSmall.Predicate28 at h10
  unfold terminalSmall.Predicate4 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate8 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  unfold terminalTransportLoss.Predicate28 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem cut37 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate18 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate12 x) (h3 : terminalSmall.Predicate13 x) (h4 : terminalSmall.Predicate14 x) (h5 : terminalSmall.Predicate17 x) (h6 : terminalSmall.Predicate2 x) (h7 : terminalSmall.Predicate20 x) (h8 : terminalSmall.Predicate29 x) (h9 : terminalSmall.Predicate35 x) (h10 : terminalSmall.Predicate4 x) (h11 : terminalSmall.Predicate5 x) (h12 : terminalSmall.Predicate8 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate1352 x) (h15 : terminalTransportLoss.Predicate17 x) (h16 : terminalTransportLoss.Predicate26 x) : False := by
  unfold flatWronskianNative6412.Predicate18 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate12 at h2
  unfold terminalSmall.Predicate13 at h3
  unfold terminalSmall.Predicate14 at h4
  unfold terminalSmall.Predicate17 at h5
  unfold terminalSmall.Predicate2 at h6
  unfold terminalSmall.Predicate20 at h7
  unfold terminalSmall.Predicate29 at h8
  unfold terminalSmall.Predicate35 at h9
  unfold terminalSmall.Predicate4 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate8 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate1352 at h14
  unfold terminalTransportLoss.Predicate17 at h15
  unfold terminalTransportLoss.Predicate26 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem cut38 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate18 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate14 x) (h6 : terminalSmall.Predicate15 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate20 x) (h10 : terminalSmall.Predicate29 x) (h11 : terminalSmall.Predicate34 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate8 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate17 x) (h17 : terminalTransportLoss.Predicate26 x) : False := by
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
  unfold terminalSmall.Predicate29 at h10
  unfold terminalSmall.Predicate34 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate8 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate17 at h16
  unfold terminalTransportLoss.Predicate26 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut39 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate18 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate14 x) (h6 : terminalSmall.Predicate15 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate2 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate26 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate34 x) (h13 : terminalSmall.Predicate4 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate26 x) : False := by
  unfold flatWronskianNative6412.Predicate18 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate14 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate2 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate26 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate34 at h12
  unfold terminalSmall.Predicate4 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate26 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut40 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate18 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate14 x) (h6 : terminalSmall.Predicate15 x) (h7 : terminalSmall.Predicate2 x) (h8 : terminalSmall.Predicate24 x) (h9 : terminalSmall.Predicate26 x) (h10 : terminalSmall.Predicate4 x) (h11 : terminalSmall.Predicate5 x) (h12 : terminalSmall.Predicate8 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate26 x) : False := by
  unfold flatWronskianNative6412.Predicate18 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate14 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate2 at h7
  unfold terminalSmall.Predicate24 at h8
  unfold terminalSmall.Predicate26 at h9
  unfold terminalSmall.Predicate4 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate8 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate26 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem cut41 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate18 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate14 x) (h6 : terminalSmall.Predicate15 x) (h7 : terminalSmall.Predicate2 x) (h8 : terminalSmall.Predicate24 x) (h9 : terminalSmall.Predicate27 x) (h10 : terminalSmall.Predicate4 x) (h11 : terminalSmall.Predicate5 x) (h12 : terminalSmall.Predicate8 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate26 x) : False := by
  unfold flatWronskianNative6412.Predicate18 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate14 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate2 at h7
  unfold terminalSmall.Predicate24 at h8
  unfold terminalSmall.Predicate27 at h9
  unfold terminalSmall.Predicate4 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate8 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate26 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem cut42 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate18 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate13 x) (h4 : terminalSmall.Predicate14 x) (h5 : terminalSmall.Predicate15 x) (h6 : terminalSmall.Predicate17 x) (h7 : terminalSmall.Predicate2 x) (h8 : terminalSmall.Predicate24 x) (h9 : terminalSmall.Predicate28 x) (h10 : terminalSmall.Predicate4 x) (h11 : terminalSmall.Predicate5 x) (h12 : terminalSmall.Predicate8 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate1352 x) (h15 : terminalTransportLoss.Predicate26 x) : False := by
  unfold flatWronskianNative6412.Predicate18 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate13 at h3
  unfold terminalSmall.Predicate14 at h4
  unfold terminalSmall.Predicate15 at h5
  unfold terminalSmall.Predicate17 at h6
  unfold terminalSmall.Predicate2 at h7
  unfold terminalSmall.Predicate24 at h8
  unfold terminalSmall.Predicate28 at h9
  unfold terminalSmall.Predicate4 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate8 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate1352 at h14
  unfold terminalTransportLoss.Predicate26 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem cut43 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate18 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate10 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate14 x) (h6 : terminalSmall.Predicate15 x) (h7 : terminalSmall.Predicate2 x) (h8 : terminalSmall.Predicate24 x) (h9 : terminalSmall.Predicate29 x) (h10 : terminalSmall.Predicate4 x) (h11 : terminalSmall.Predicate5 x) (h12 : terminalSmall.Predicate8 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate26 x) : False := by
  unfold flatWronskianNative6412.Predicate18 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate10 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate14 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate2 at h7
  unfold terminalSmall.Predicate24 at h8
  unfold terminalSmall.Predicate29 at h9
  unfold terminalSmall.Predicate4 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate8 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate26 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem cut44 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate19 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate15 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate3 x) (h9 : terminalSmall.Predicate32 x) (h10 : terminalSmall.Predicate4 x) (h11 : terminalSmall.Predicate5 x) (h12 : terminalSmall.Predicate8 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold flatWronskianNative6412.Predicate19 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate3 at h8
  unfold terminalSmall.Predicate32 at h9
  unfold terminalSmall.Predicate4 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate8 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate1352 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem cut45 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate19 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate20 x) (h10 : terminalSmall.Predicate3 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate34 x) (h13 : terminalSmall.Predicate4 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate19 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate20 at h9
  unfold terminalSmall.Predicate3 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate34 at h12
  unfold terminalSmall.Predicate4 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut46 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate19 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate12 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate16 x) (h6 : terminalSmall.Predicate17 x) (h7 : terminalSmall.Predicate20 x) (h8 : terminalSmall.Predicate21 x) (h9 : terminalSmall.Predicate3 x) (h10 : terminalSmall.Predicate35 x) (h11 : terminalSmall.Predicate4 x) (h12 : terminalSmall.Predicate5 x) (h13 : terminalSmall.Predicate8 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold flatWronskianNative6412.Predicate19 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate12 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate16 at h5
  unfold terminalSmall.Predicate17 at h6
  unfold terminalSmall.Predicate20 at h7
  unfold terminalSmall.Predicate21 at h8
  unfold terminalSmall.Predicate3 at h9
  unfold terminalSmall.Predicate35 at h10
  unfold terminalSmall.Predicate4 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate8 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem cut47 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate19 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate12 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate14 x) (h6 : terminalSmall.Predicate16 x) (h7 : terminalSmall.Predicate17 x) (h8 : terminalSmall.Predicate20 x) (h9 : terminalSmall.Predicate26 x) (h10 : terminalSmall.Predicate3 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate35 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) (h16 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate19 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate12 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate14 at h5
  unfold terminalSmall.Predicate16 at h6
  unfold terminalSmall.Predicate17 at h7
  unfold terminalSmall.Predicate20 at h8
  unfold terminalSmall.Predicate26 at h9
  unfold terminalSmall.Predicate3 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate35 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  unfold terminalTransportLoss.Predicate28 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem cut48 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate19 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate12 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate14 x) (h6 : terminalSmall.Predicate16 x) (h7 : terminalSmall.Predicate17 x) (h8 : terminalSmall.Predicate20 x) (h9 : terminalSmall.Predicate27 x) (h10 : terminalSmall.Predicate3 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate35 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) (h16 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate19 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate12 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate14 at h5
  unfold terminalSmall.Predicate16 at h6
  unfold terminalSmall.Predicate17 at h7
  unfold terminalSmall.Predicate20 at h8
  unfold terminalSmall.Predicate27 at h9
  unfold terminalSmall.Predicate3 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate35 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  unfold terminalTransportLoss.Predicate28 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem cut49 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate19 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate12 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate14 x) (h6 : terminalSmall.Predicate16 x) (h7 : terminalSmall.Predicate17 x) (h8 : terminalSmall.Predicate20 x) (h9 : terminalSmall.Predicate28 x) (h10 : terminalSmall.Predicate3 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate35 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) (h16 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate19 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate12 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate14 at h5
  unfold terminalSmall.Predicate16 at h6
  unfold terminalSmall.Predicate17 at h7
  unfold terminalSmall.Predicate20 at h8
  unfold terminalSmall.Predicate28 at h9
  unfold terminalSmall.Predicate3 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate35 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  unfold terminalTransportLoss.Predicate28 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem cut50 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate19 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate12 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate14 x) (h6 : terminalSmall.Predicate16 x) (h7 : terminalSmall.Predicate17 x) (h8 : terminalSmall.Predicate20 x) (h9 : terminalSmall.Predicate29 x) (h10 : terminalSmall.Predicate3 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate35 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) (h16 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate19 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate12 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate14 at h5
  unfold terminalSmall.Predicate16 at h6
  unfold terminalSmall.Predicate17 at h7
  unfold terminalSmall.Predicate20 at h8
  unfold terminalSmall.Predicate29 at h9
  unfold terminalSmall.Predicate3 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate35 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  unfold terminalTransportLoss.Predicate28 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem cut51 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate19 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate26 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate34 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate19 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate26 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate34 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut52 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate19 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate27 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate34 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate19 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate27 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate34 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut53 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate19 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate28 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate34 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate19 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate28 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate34 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut54 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate19 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate29 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate34 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate19 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate29 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate34 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut55 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate19 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate21 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate26 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate19 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate21 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate26 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut56 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate19 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate21 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate27 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate19 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate21 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate27 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut57 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate19 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate21 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate28 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate19 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate21 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate28 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut58 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate19 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate21 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate29 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate19 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate21 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate29 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut59 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate19 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate12 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate14 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate26 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate19 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate12 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate14 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate26 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut60 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate19 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate12 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate14 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate27 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate19 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate12 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate14 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate27 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut61 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate19 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate12 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate14 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate28 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate19 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate12 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate14 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate28 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut62 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate19 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate12 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate14 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate29 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate19 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate12 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate14 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate29 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut63 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate20 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate15 x) (h6 : terminalSmall.Predicate16 x) (h7 : terminalSmall.Predicate17 x) (h8 : terminalSmall.Predicate3 x) (h9 : terminalSmall.Predicate32 x) (h10 : terminalSmall.Predicate4 x) (h11 : terminalSmall.Predicate5 x) (h12 : terminalSmall.Predicate9 x) (h13 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold flatWronskianNative6412.Predicate20 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate15 at h5
  unfold terminalSmall.Predicate16 at h6
  unfold terminalSmall.Predicate17 at h7
  unfold terminalSmall.Predicate3 at h8
  unfold terminalSmall.Predicate32 at h9
  unfold terminalSmall.Predicate4 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate9 at h12
  unfold terminalTransportLoss.Predicate1352 at h13
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
private theorem cut64 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate20 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate20 x) (h10 : terminalSmall.Predicate3 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate34 x) (h13 : terminalSmall.Predicate4 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate20 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate20 at h9
  unfold terminalSmall.Predicate3 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate34 at h12
  unfold terminalSmall.Predicate4 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut65 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate20 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate13 x) (h5 : terminalSmall.Predicate16 x) (h6 : terminalSmall.Predicate20 x) (h7 : terminalSmall.Predicate21 x) (h8 : terminalSmall.Predicate3 x) (h9 : terminalSmall.Predicate33 x) (h10 : terminalSmall.Predicate35 x) (h11 : terminalSmall.Predicate4 x) (h12 : terminalSmall.Predicate5 x) (h13 : terminalSmall.Predicate8 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold flatWronskianNative6412.Predicate20 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate13 at h4
  unfold terminalSmall.Predicate16 at h5
  unfold terminalSmall.Predicate20 at h6
  unfold terminalSmall.Predicate21 at h7
  unfold terminalSmall.Predicate3 at h8
  unfold terminalSmall.Predicate33 at h9
  unfold terminalSmall.Predicate35 at h10
  unfold terminalSmall.Predicate4 at h11
  unfold terminalSmall.Predicate5 at h12
  unfold terminalSmall.Predicate8 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem cut66 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate20 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate20 x) (h9 : terminalSmall.Predicate26 x) (h10 : terminalSmall.Predicate3 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate35 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) (h16 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate20 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate20 at h8
  unfold terminalSmall.Predicate26 at h9
  unfold terminalSmall.Predicate3 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate35 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  unfold terminalTransportLoss.Predicate28 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem cut67 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate20 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate20 x) (h9 : terminalSmall.Predicate27 x) (h10 : terminalSmall.Predicate3 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate35 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) (h16 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate20 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate20 at h8
  unfold terminalSmall.Predicate27 at h9
  unfold terminalSmall.Predicate3 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate35 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  unfold terminalTransportLoss.Predicate28 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem cut68 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate20 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate20 x) (h9 : terminalSmall.Predicate28 x) (h10 : terminalSmall.Predicate3 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate35 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) (h16 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate20 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate20 at h8
  unfold terminalSmall.Predicate28 at h9
  unfold terminalSmall.Predicate3 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate35 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  unfold terminalTransportLoss.Predicate28 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem cut69 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate20 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate20 x) (h9 : terminalSmall.Predicate29 x) (h10 : terminalSmall.Predicate3 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate35 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) (h16 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate20 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate20 at h8
  unfold terminalSmall.Predicate29 at h9
  unfold terminalSmall.Predicate3 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate35 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  unfold terminalTransportLoss.Predicate28 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem cut70 (x : ℕ→ℚ) (h0 : Aux101 x) (h1 : flatWronskianNative6412.Predicate20 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate1 x) (h4 : terminalSmall.Predicate10 x) (h5 : terminalSmall.Predicate11 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate14 x) (h8 : terminalSmall.Predicate15 x) (h9 : terminalSmall.Predicate16 x) (h10 : terminalSmall.Predicate24 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate34 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold Aux101 at h0
  unfold flatWronskianNative6412.Predicate20 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate1 at h3
  unfold terminalSmall.Predicate10 at h4
  unfold terminalSmall.Predicate11 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate14 at h7
  unfold terminalSmall.Predicate15 at h8
  unfold terminalSmall.Predicate16 at h9
  unfold terminalSmall.Predicate24 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate34 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut71 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate20 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate21 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate3 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate35 x) (h13 : terminalSmall.Predicate4 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate20 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate21 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate3 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate35 at h12
  unfold terminalSmall.Predicate4 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut72 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate20 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate22 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate26 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate20 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate22 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate26 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut73 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate20 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate17 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate27 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate20 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate17 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate27 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut74 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate20 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate12 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate14 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate28 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate20 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate12 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate14 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate28 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut75 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate20 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate12 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate14 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate29 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate20 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate12 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate14 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate29 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut76 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate20 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate17 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate26 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate20 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate17 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate26 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut77 (x : ℕ→ℚ) (h0 : Aux101 x) (h1 : flatWronskianNative6412.Predicate21 x) (h2 : terminalSmall.Predicate0 x) (h3 : terminalSmall.Predicate1 x) (h4 : terminalSmall.Predicate10 x) (h5 : terminalSmall.Predicate11 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate3 x) (h10 : terminalSmall.Predicate32 x) (h11 : terminalSmall.Predicate5 x) (h12 : terminalSmall.Predicate8 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold Aux101 at h0
  unfold flatWronskianNative6412.Predicate21 at h1
  unfold terminalSmall.Predicate0 at h2
  unfold terminalSmall.Predicate1 at h3
  unfold terminalSmall.Predicate10 at h4
  unfold terminalSmall.Predicate11 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate3 at h9
  unfold terminalSmall.Predicate32 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate8 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate1352 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem cut78 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate21 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate20 x) (h10 : terminalSmall.Predicate3 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate34 x) (h13 : terminalSmall.Predicate4 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate21 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate20 at h9
  unfold terminalSmall.Predicate3 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate34 at h12
  unfold terminalSmall.Predicate4 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut79 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate21 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate16 x) (h7 : terminalSmall.Predicate20 x) (h8 : terminalSmall.Predicate21 x) (h9 : terminalSmall.Predicate3 x) (h10 : terminalSmall.Predicate33 x) (h11 : terminalSmall.Predicate35 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold flatWronskianNative6412.Predicate21 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate16 at h6
  unfold terminalSmall.Predicate20 at h7
  unfold terminalSmall.Predicate21 at h8
  unfold terminalSmall.Predicate3 at h9
  unfold terminalSmall.Predicate33 at h10
  unfold terminalSmall.Predicate35 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem cut80 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate21 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate20 x) (h9 : terminalSmall.Predicate26 x) (h10 : terminalSmall.Predicate3 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate35 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) (h16 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate21 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate20 at h8
  unfold terminalSmall.Predicate26 at h9
  unfold terminalSmall.Predicate3 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate35 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  unfold terminalTransportLoss.Predicate28 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem cut81 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate21 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate20 x) (h9 : terminalSmall.Predicate27 x) (h10 : terminalSmall.Predicate3 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate35 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) (h16 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate21 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate20 at h8
  unfold terminalSmall.Predicate27 at h9
  unfold terminalSmall.Predicate3 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate35 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  unfold terminalTransportLoss.Predicate28 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem cut82 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate21 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate20 x) (h9 : terminalSmall.Predicate28 x) (h10 : terminalSmall.Predicate3 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate35 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) (h16 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate21 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate20 at h8
  unfold terminalSmall.Predicate28 at h9
  unfold terminalSmall.Predicate3 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate35 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  unfold terminalTransportLoss.Predicate28 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem cut83 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate21 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate20 x) (h9 : terminalSmall.Predicate29 x) (h10 : terminalSmall.Predicate3 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate35 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) (h16 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate21 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate20 at h8
  unfold terminalSmall.Predicate29 at h9
  unfold terminalSmall.Predicate3 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate35 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  unfold terminalTransportLoss.Predicate28 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem cut84 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate21 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate26 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate34 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate17 x) : False := by
  unfold flatWronskianNative6412.Predicate21 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate26 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate34 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate17 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut85 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate21 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate27 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate34 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate21 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate27 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate34 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut86 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate21 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate28 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate34 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate21 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate28 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate34 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut87 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate21 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate29 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate34 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate21 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate29 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate34 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut88 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate21 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate21 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate26 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate21 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate21 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate26 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut89 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate21 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate21 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate27 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate21 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate21 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate27 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut90 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate21 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate21 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate28 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate21 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate21 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate28 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut91 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate21 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate21 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate29 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate21 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate21 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate29 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut92 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate21 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate12 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate14 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate26 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate21 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate12 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate14 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate26 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut93 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate21 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate12 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate14 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate27 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate21 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate12 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate14 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate27 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut94 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate21 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate12 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate14 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate28 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate21 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate12 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate14 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate28 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut95 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate21 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate12 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate14 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate29 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate21 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate12 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate14 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate29 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut96 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate22 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate15 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate3 x) (h9 : terminalSmall.Predicate32 x) (h10 : terminalSmall.Predicate4 x) (h11 : terminalSmall.Predicate5 x) (h12 : terminalSmall.Predicate8 x) (h13 : terminalSmall.Predicate9 x) (h14 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold flatWronskianNative6412.Predicate22 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate15 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate3 at h8
  unfold terminalSmall.Predicate32 at h9
  unfold terminalSmall.Predicate4 at h10
  unfold terminalSmall.Predicate5 at h11
  unfold terminalSmall.Predicate8 at h12
  unfold terminalSmall.Predicate9 at h13
  unfold terminalTransportLoss.Predicate1352 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem cut97 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate22 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate20 x) (h10 : terminalSmall.Predicate3 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate34 x) (h13 : terminalSmall.Predicate4 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate22 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate20 at h9
  unfold terminalSmall.Predicate3 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate34 at h12
  unfold terminalSmall.Predicate4 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut98 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate22 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate16 x) (h7 : terminalSmall.Predicate20 x) (h8 : terminalSmall.Predicate21 x) (h9 : terminalSmall.Predicate3 x) (h10 : terminalSmall.Predicate33 x) (h11 : terminalSmall.Predicate35 x) (h12 : terminalSmall.Predicate4 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) : False := by
  unfold flatWronskianNative6412.Predicate22 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate16 at h6
  unfold terminalSmall.Predicate20 at h7
  unfold terminalSmall.Predicate21 at h8
  unfold terminalSmall.Predicate3 at h9
  unfold terminalSmall.Predicate33 at h10
  unfold terminalSmall.Predicate35 at h11
  unfold terminalSmall.Predicate4 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem cut99 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate22 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate20 x) (h9 : terminalSmall.Predicate26 x) (h10 : terminalSmall.Predicate3 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate35 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) (h16 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate22 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate20 at h8
  unfold terminalSmall.Predicate26 at h9
  unfold terminalSmall.Predicate3 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate35 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  unfold terminalTransportLoss.Predicate28 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem cut100 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate22 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate20 x) (h9 : terminalSmall.Predicate27 x) (h10 : terminalSmall.Predicate3 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate35 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) (h16 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate22 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate20 at h8
  unfold terminalSmall.Predicate27 at h9
  unfold terminalSmall.Predicate3 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate35 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  unfold terminalTransportLoss.Predicate28 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem cut101 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate22 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate20 x) (h9 : terminalSmall.Predicate28 x) (h10 : terminalSmall.Predicate3 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate35 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) (h16 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate22 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate20 at h8
  unfold terminalSmall.Predicate28 at h9
  unfold terminalSmall.Predicate3 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate35 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  unfold terminalTransportLoss.Predicate28 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem cut102 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate22 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate11 x) (h4 : terminalSmall.Predicate12 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate20 x) (h9 : terminalSmall.Predicate29 x) (h10 : terminalSmall.Predicate3 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate35 x) (h13 : terminalSmall.Predicate5 x) (h14 : terminalSmall.Predicate9 x) (h15 : terminalTransportLoss.Predicate1352 x) (h16 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate22 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate11 at h3
  unfold terminalSmall.Predicate12 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate20 at h8
  unfold terminalSmall.Predicate29 at h9
  unfold terminalSmall.Predicate3 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate35 at h12
  unfold terminalSmall.Predicate5 at h13
  unfold terminalSmall.Predicate9 at h14
  unfold terminalTransportLoss.Predicate1352 at h15
  unfold terminalTransportLoss.Predicate28 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem cut103 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate22 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate15 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate3 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate34 x) (h13 : terminalSmall.Predicate4 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate22 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate15 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate3 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate34 at h12
  unfold terminalSmall.Predicate4 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut104 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate22 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate21 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate3 x) (h11 : terminalSmall.Predicate33 x) (h12 : terminalSmall.Predicate35 x) (h13 : terminalSmall.Predicate4 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate22 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate21 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate3 at h10
  unfold terminalSmall.Predicate33 at h11
  unfold terminalSmall.Predicate35 at h12
  unfold terminalSmall.Predicate4 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut105 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate22 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate13 x) (h6 : terminalSmall.Predicate14 x) (h7 : terminalSmall.Predicate16 x) (h8 : terminalSmall.Predicate22 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate26 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate22 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate13 at h5
  unfold terminalSmall.Predicate14 at h6
  unfold terminalSmall.Predicate16 at h7
  unfold terminalSmall.Predicate22 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate26 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut106 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate22 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate12 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate14 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate27 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate22 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate12 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate14 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate27 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut107 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate22 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate12 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate14 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate28 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate22 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate12 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate14 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate28 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut108 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate22 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate12 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate14 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate29 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate22 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate12 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate14 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate29 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem cut109 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate22 x) (h1 : terminalSmall.Predicate0 x) (h2 : terminalSmall.Predicate1 x) (h3 : terminalSmall.Predicate10 x) (h4 : terminalSmall.Predicate11 x) (h5 : terminalSmall.Predicate12 x) (h6 : terminalSmall.Predicate13 x) (h7 : terminalSmall.Predicate14 x) (h8 : terminalSmall.Predicate16 x) (h9 : terminalSmall.Predicate24 x) (h10 : terminalSmall.Predicate26 x) (h11 : terminalSmall.Predicate3 x) (h12 : terminalSmall.Predicate33 x) (h13 : terminalSmall.Predicate35 x) (h14 : terminalSmall.Predicate5 x) (h15 : terminalSmall.Predicate9 x) (h16 : terminalTransportLoss.Predicate1352 x) (h17 : terminalTransportLoss.Predicate28 x) : False := by
  unfold flatWronskianNative6412.Predicate22 at h0
  unfold terminalSmall.Predicate0 at h1
  unfold terminalSmall.Predicate1 at h2
  unfold terminalSmall.Predicate10 at h3
  unfold terminalSmall.Predicate11 at h4
  unfold terminalSmall.Predicate12 at h5
  unfold terminalSmall.Predicate13 at h6
  unfold terminalSmall.Predicate14 at h7
  unfold terminalSmall.Predicate16 at h8
  unfold terminalSmall.Predicate24 at h9
  unfold terminalSmall.Predicate26 at h10
  unfold terminalSmall.Predicate3 at h11
  unfold terminalSmall.Predicate33 at h12
  unfold terminalSmall.Predicate35 at h13
  unfold terminalSmall.Predicate5 at h14
  unfold terminalSmall.Predicate9 at h15
  unfold terminalTransportLoss.Predicate1352 at h16
  unfold terminalTransportLoss.Predicate28 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
theorem exclude (x : ℕ→ℚ) (z : TerminalComparisonRows x)
    (rd : terminalTransportLoss.Predicate17 x) (re : terminalTransportLoss.Predicate26 x)
    (rf : terminalTransportLoss.Predicate28 x) (rg : terminalTransportLoss.Predicate1350 x)
    (rh : terminalTransportLoss.Predicate1351 x) (ri : terminalTransportLoss.Predicate1352 x)
    (a100 : Aux100 x) (a101 : Aux101 x) (a106 : Aux106 x) (price : flatWronskianNative6412.PriceFailure x)  : False := by
  rcases price with t0|t0|t0|t0|t0|t0
  · rcases z.first with t1|t1
    · rcases z.fourth with t2|t2|t2
      · rcases z.shifted with t3|t3
        · rcases z.polar with t4|t4
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut2 x t0 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut3 x t0 z.base0 z.base10 z.base14 z.base15 z.base17 z.base2 t2 t5 z.base4 z.base5 z.base9 ri rf
            · exact cut4 x t0 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base2 t1 t5 t3 t4 z.base4 z.base5 z.base8 z.base9 ri rd
            · exact cut5 x t0 z.base0 z.base10 z.base14 z.base15 z.base17 z.base2 t2 t5 z.base4 z.base5 z.base9 ri re
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut2 x t0 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut3 x t0 z.base0 z.base10 z.base14 z.base15 z.base17 z.base2 t2 t5 z.base4 z.base5 z.base9 ri rf
            · exact cut6 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut5 x t0 z.base0 z.base10 z.base14 z.base15 z.base17 z.base2 t2 t5 z.base4 z.base5 z.base9 ri re
        · rcases z.polar with t4|t4
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut2 x t0 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut3 x t0 z.base0 z.base10 z.base14 z.base15 z.base17 z.base2 t2 t5 z.base4 z.base5 z.base9 ri rf
            · exact cut7 x t0 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut5 x t0 z.base0 z.base10 z.base14 z.base15 z.base17 z.base2 t2 t5 z.base4 z.base5 z.base9 ri re
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut2 x t0 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut3 x t0 z.base0 z.base10 z.base14 z.base15 z.base17 z.base2 t2 t5 z.base4 z.base5 z.base9 ri rf
            · exact cut7 x t0 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut5 x t0 z.base0 z.base10 z.base14 z.base15 z.base17 z.base2 t2 t5 z.base4 z.base5 z.base9 ri re
      · rcases z.shifted with t3|t3
        · rcases z.polar with t4|t4
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut2 x t0 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut8 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut4 x t0 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base2 t1 t5 t3 t4 z.base4 z.base5 z.base8 z.base9 ri rd
            · exact cut9 x t0 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 t2 t5 t3 z.base4 z.base5 z.base9 rd rf
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut2 x t0 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut8 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut6 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut9 x t0 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 t2 t5 t3 z.base4 z.base5 z.base9 rd rf
        · rcases z.polar with t4|t4
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut2 x t0 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut10 x t0 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut7 x t0 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut11 x t0 z.base0 z.base10 z.base14 z.base15 z.base16 z.base17 z.base2 t1 t5 t4 z.base4 z.base5 z.base9 ri rf
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut2 x t0 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut10 x t0 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut7 x t0 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut12 x t0 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base16 z.base2 t1 t5 t3 z.base4 z.base5 z.base9 ri re
      · rcases z.shifted with t3|t3
        · rcases z.polar with t4|t4
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut2 x t0 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut8 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut4 x t0 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base2 t1 t5 t3 t4 z.base4 z.base5 z.base8 z.base9 ri rd
            · exact cut11 x t0 z.base0 z.base10 z.base14 z.base15 z.base16 z.base17 z.base2 t1 t5 t4 z.base4 z.base5 z.base9 ri rf
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut2 x t0 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut8 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut6 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut13 x t0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9 ri
        · rcases z.polar with t4|t4
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut2 x t0 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut10 x t0 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut7 x t0 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut11 x t0 z.base0 z.base10 z.base14 z.base15 z.base16 z.base17 z.base2 t1 t5 t4 z.base4 z.base5 z.base9 ri rf
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut2 x t0 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut10 x t0 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut7 x t0 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut12 x t0 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base16 z.base2 t1 t5 t3 z.base4 z.base5 z.base9 ri re
    · rcases z.fourth with t2|t2|t2
      · rcases z.shifted with t3|t3
        · rcases z.polar with t4|t4
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut14 x t0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9 ri
            · exact cut3 x t0 z.base0 z.base10 z.base14 z.base15 z.base17 z.base2 t2 t5 z.base4 z.base5 z.base9 ri rf
            · exact cut6 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut5 x t0 z.base0 z.base10 z.base14 z.base15 z.base17 z.base2 t2 t5 z.base4 z.base5 z.base9 ri re
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut14 x t0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9 ri
            · exact cut3 x t0 z.base0 z.base10 z.base14 z.base15 z.base17 z.base2 t2 t5 z.base4 z.base5 z.base9 ri rf
            · exact cut6 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut5 x t0 z.base0 z.base10 z.base14 z.base15 z.base17 z.base2 t2 t5 z.base4 z.base5 z.base9 ri re
        · rcases z.polar with t4|t4
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut15 x t0 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut3 x t0 z.base0 z.base10 z.base14 z.base15 z.base17 z.base2 t2 t5 z.base4 z.base5 z.base9 ri rf
            · exact cut16 x t0 z.base0 z.base10 z.base14 z.base15 z.base17 z.base2 t2 t5 z.base4 z.base5 z.base9 ri rf
            · exact cut5 x t0 z.base0 z.base10 z.base14 z.base15 z.base17 z.base2 t2 t5 z.base4 z.base5 z.base9 ri re
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut15 x t0 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut3 x t0 z.base0 z.base10 z.base14 z.base15 z.base17 z.base2 t2 t5 z.base4 z.base5 z.base9 ri rf
            · exact cut16 x t0 z.base0 z.base10 z.base14 z.base15 z.base17 z.base2 t2 t5 z.base4 z.base5 z.base9 ri rf
            · exact cut5 x t0 z.base0 z.base10 z.base14 z.base15 z.base17 z.base2 t2 t5 z.base4 z.base5 z.base9 ri re
      · rcases z.shifted with t3|t3
        · rcases z.polar with t4|t4
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut14 x t0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9 ri
            · exact cut8 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut6 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut9 x t0 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 t2 t5 t3 z.base4 z.base5 z.base9 rd rf
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut14 x t0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9 ri
            · exact cut8 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut6 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut9 x t0 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 t2 t5 t3 z.base4 z.base5 z.base9 rd rf
        · rcases z.polar with t4|t4
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut15 x t0 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut17 x t0 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 t1 t5 t3 t4 z.base4 z.base5 z.base9 ri re
            · exact cut18 x t0 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 t2 t1 t5 z.base4 z.base5 z.base9 ri re
            · exact cut19 x t0 z.base0 z.base10 z.base11 z.base14 z.base15 z.base2 t2 t5 t3 t4 z.base4 z.base5 z.base9 ri rd
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut15 x t0 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut20 x t0 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut18 x t0 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 t2 t1 t5 z.base4 z.base5 z.base9 ri re
            · exact cut21 x t0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 t1 t5 t3 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9 rd rf
      · rcases z.shifted with t3|t3
        · rcases z.polar with t4|t4
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut14 x t0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9 ri
            · exact cut8 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut6 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut13 x t0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9 ri
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut14 x t0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9 ri
            · exact cut8 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut6 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut13 x t0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9 ri
        · rcases z.polar with t4|t4
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut15 x t0 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut17 x t0 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 t1 t5 t3 t4 z.base4 z.base5 z.base9 ri re
            · exact cut22 x t0 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut21 x t0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 t1 t5 t3 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9 rd rf
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut15 x t0 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut20 x t0 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut22 x t0 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut21 x t0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 t1 t5 t3 z.base4 z.base5 z.base6 z.base7 z.base8 z.base9 rd rf
  · rcases z.first with t1|t1
    · rcases z.fourth with t2|t2|t2
      · rcases z.shifted with t3|t3
        · rcases z.polar with t4|t4
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut23 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut24 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut25 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut26 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut23 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut24 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut25 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut26 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
        · rcases z.polar with t4|t4
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut27 x t0 z.base0 z.base10 z.base11 z.base14 z.base15 z.base16 z.base2 t1 t5 t4 z.base4 z.base5 z.base8 z.base9 ri re
            · exact cut28 x t0 z.base0 z.base10 z.base14 z.base15 z.base17 z.base2 t2 t5 z.base4 z.base5 z.base9 ri rf
            · exact cut29 x t0 z.base0 z.base10 z.base14 z.base15 z.base17 z.base2 t2 t5 z.base4 z.base5 z.base9 ri re
            · exact cut30 x t0 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 t2 t5 z.base4 z.base5 z.base8 z.base9 rf
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut31 x t0 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut28 x t0 z.base0 z.base10 z.base14 z.base15 z.base17 z.base2 t2 t5 z.base4 z.base5 z.base9 ri rf
            · exact cut29 x t0 z.base0 z.base10 z.base14 z.base15 z.base17 z.base2 t2 t5 z.base4 z.base5 z.base9 ri re
            · exact cut30 x t0 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 t2 t5 z.base4 z.base5 z.base8 z.base9 rf
      · rcases z.shifted with t3|t3
        · rcases z.polar with t4|t4
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut23 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut24 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut25 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut26 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut23 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut24 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut25 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut26 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
        · rcases z.polar with t4|t4
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut27 x t0 z.base0 z.base10 z.base11 z.base14 z.base15 z.base16 z.base2 t1 t5 t4 z.base4 z.base5 z.base8 z.base9 ri re
            · exact cut32 x t0 z.base0 z.base10 z.base11 z.base14 z.base15 z.base16 z.base2 t1 t2 t5 t4 z.base4 z.base5 z.base9 rg re
            · exact cut33 x t0 z.base0 z.base10 z.base14 z.base15 z.base16 z.base17 z.base2 t1 t5 t4 z.base4 z.base5 z.base9 ri re
            · exact cut34 x t0 z.base0 z.base10 z.base11 z.base14 z.base15 z.base2 t2 t5 t3 t4 z.base4 z.base5 z.base9 ri rd
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut31 x t0 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut35 x t0 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut36 x t0 z.base0 z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 ri rf
            · exact cut37 x t0 z.base0 z.base12 z.base13 z.base14 z.base17 z.base2 t1 t5 t4 z.base4 z.base5 z.base8 z.base9 ri rd re
      · rcases z.shifted with t3|t3
        · rcases z.polar with t4|t4
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut23 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut24 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut25 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut26 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut23 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut24 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut25 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut26 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
        · rcases z.polar with t4|t4
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut27 x t0 z.base0 z.base10 z.base11 z.base14 z.base15 z.base16 z.base2 t1 t5 t4 z.base4 z.base5 z.base8 z.base9 ri re
            · exact cut35 x t0 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut33 x t0 z.base0 z.base10 z.base14 z.base15 z.base16 z.base17 z.base2 t1 t5 t4 z.base4 z.base5 z.base9 ri re
            · exact cut38 x t0 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 t1 t5 t4 z.base4 z.base5 z.base8 z.base9 rd re
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut31 x t0 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut35 x t0 z.base0 z.base10 z.base11 z.base12 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut36 x t0 z.base0 z.base10 z.base12 z.base13 z.base14 z.base15 z.base17 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 ri rf
            · exact cut37 x t0 z.base0 z.base12 z.base13 z.base14 z.base17 z.base2 t1 t5 t4 z.base4 z.base5 z.base8 z.base9 ri rd re
    · rcases z.fourth with t2|t2|t2
      · rcases z.shifted with t3|t3
        · rcases z.polar with t4|t4
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut23 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut24 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut25 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut26 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut23 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut24 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut25 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut26 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
        · rcases z.polar with t4|t4
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut39 x t0 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 t1 t5 t3 t4 z.base4 z.base5 z.base9 ri re
            · exact cut28 x t0 z.base0 z.base10 z.base14 z.base15 z.base17 z.base2 t2 t5 z.base4 z.base5 z.base9 ri rf
            · exact cut29 x t0 z.base0 z.base10 z.base14 z.base15 z.base17 z.base2 t2 t5 z.base4 z.base5 z.base9 ri re
            · exact cut30 x t0 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 t2 t5 z.base4 z.base5 z.base8 z.base9 rf
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut40 x t0 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut28 x t0 z.base0 z.base10 z.base14 z.base15 z.base17 z.base2 t2 t5 z.base4 z.base5 z.base9 ri rf
            · exact cut29 x t0 z.base0 z.base10 z.base14 z.base15 z.base17 z.base2 t2 t5 z.base4 z.base5 z.base9 ri re
            · exact cut30 x t0 z.base0 z.base10 z.base11 z.base14 z.base15 z.base17 z.base2 t2 t5 z.base4 z.base5 z.base8 z.base9 rf
      · rcases z.shifted with t3|t3
        · rcases z.polar with t4|t4
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut23 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut24 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut25 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut26 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut23 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut24 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut25 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut26 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
        · rcases z.polar with t4|t4
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut39 x t0 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 t1 t5 t3 t4 z.base4 z.base5 z.base9 ri re
            · exact cut41 x t0 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut42 x t0 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 ri re
            · exact cut34 x t0 z.base0 z.base10 z.base11 z.base14 z.base15 z.base2 t2 t5 t3 t4 z.base4 z.base5 z.base9 ri rd
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut40 x t0 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut41 x t0 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut42 x t0 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 ri re
            · exact cut43 x t0 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
      · rcases z.shifted with t3|t3
        · rcases z.polar with t4|t4
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut23 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut24 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut25 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut26 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut23 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut24 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut25 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
            · exact cut26 x t0 z.base0 z.base10 z.base11 z.base13 z.base15 z.base16 z.base2 t5 t3 z.base4 z.base5 z.base8 z.base9 ri
        · rcases z.polar with t4|t4
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut39 x t0 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 z.base2 t1 t5 t3 t4 z.base4 z.base5 z.base9 ri re
            · exact cut41 x t0 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut42 x t0 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 ri re
            · exact cut43 x t0 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut40 x t0 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut41 x t0 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
            · exact cut42 x t0 z.base0 z.base10 z.base13 z.base14 z.base15 z.base17 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 ri re
            · exact cut43 x t0 z.base0 z.base10 z.base11 z.base13 z.base14 z.base15 z.base2 t1 t5 z.base4 z.base5 z.base8 z.base9 re
  · rcases z.first with t1|t1
    · rcases z.fourth with t2|t2|t2
      · rcases z.shifted with t3|t3
        · exact cut44 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 t3 z.base4 z.base5 z.base8 z.base9 ri
        · rcases z.polar with t4|t4
          · exact cut45 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 z.base3 t3 t4 z.base4 z.base5 z.base9 ri rf
          · exact cut46 x t0 z.base0 z.base1 z.base12 z.base13 z.base16 z.base17 t1 t2 z.base3 t4 z.base4 z.base5 z.base8 z.base9 ri
      · rcases z.shifted with t3|t3
        · exact cut44 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 t3 z.base4 z.base5 z.base8 z.base9 ri
        · rcases z.polar with t4|t4
          · exact cut45 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 z.base3 t3 t4 z.base4 z.base5 z.base9 ri rf
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut47 x t0 z.base0 z.base1 z.base12 z.base13 z.base14 z.base16 z.base17 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut48 x t0 z.base0 z.base1 z.base12 z.base13 z.base14 z.base16 z.base17 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut49 x t0 z.base0 z.base1 z.base12 z.base13 z.base14 z.base16 z.base17 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut50 x t0 z.base0 z.base1 z.base12 z.base13 z.base14 z.base16 z.base17 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
      · rcases z.shifted with t3|t3
        · exact cut44 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 t3 z.base4 z.base5 z.base8 z.base9 ri
        · rcases z.polar with t4|t4
          · exact cut45 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 z.base3 t3 t4 z.base4 z.base5 z.base9 ri rf
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut47 x t0 z.base0 z.base1 z.base12 z.base13 z.base14 z.base16 z.base17 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut48 x t0 z.base0 z.base1 z.base12 z.base13 z.base14 z.base16 z.base17 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut49 x t0 z.base0 z.base1 z.base12 z.base13 z.base14 z.base16 z.base17 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut50 x t0 z.base0 z.base1 z.base12 z.base13 z.base14 z.base16 z.base17 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
    · rcases z.fourth with t2|t2|t2
      · rcases z.shifted with t3|t3
        · exact cut44 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 t3 z.base4 z.base5 z.base8 z.base9 ri
        · rcases z.polar with t4|t4
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut51 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut52 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut53 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut54 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut55 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base16 t2 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut56 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base16 t2 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut57 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base16 t2 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut58 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base16 t2 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
      · rcases z.shifted with t3|t3
        · exact cut44 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 t3 z.base4 z.base5 z.base8 z.base9 ri
        · rcases z.polar with t4|t4
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut51 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut52 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut53 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut54 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut59 x t0 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut60 x t0 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut61 x t0 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut62 x t0 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
      · rcases z.shifted with t3|t3
        · exact cut44 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 t3 z.base4 z.base5 z.base8 z.base9 ri
        · rcases z.polar with t4|t4
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut51 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut52 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut53 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut54 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut59 x t0 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut60 x t0 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut61 x t0 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut62 x t0 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
  · rcases z.first with t1|t1
    · rcases z.fourth with t2|t2|t2
      · rcases z.shifted with t3|t3
        · exact cut63 x t0 z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 t3 z.base4 z.base5 z.base9 ri
        · rcases z.polar with t4|t4
          · exact cut64 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 z.base3 t3 t4 z.base4 z.base5 z.base9 ri rf
          · exact cut65 x t0 z.base0 z.base1 z.base11 z.base13 z.base16 t1 t2 z.base3 t3 t4 z.base4 z.base5 z.base8 z.base9 ri
      · rcases z.shifted with t3|t3
        · exact cut63 x t0 z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 t3 z.base4 z.base5 z.base9 ri
        · rcases z.polar with t4|t4
          · exact cut64 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 z.base3 t3 t4 z.base4 z.base5 z.base9 ri rf
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut66 x t0 z.base0 z.base1 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut67 x t0 z.base0 z.base1 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut68 x t0 z.base0 z.base1 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut69 x t0 z.base0 z.base1 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
      · rcases z.shifted with t3|t3
        · exact cut63 x t0 z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 t3 z.base4 z.base5 z.base9 ri
        · rcases z.polar with t4|t4
          · exact cut64 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 z.base3 t3 t4 z.base4 z.base5 z.base9 ri rf
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut66 x t0 z.base0 z.base1 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut67 x t0 z.base0 z.base1 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut68 x t0 z.base0 z.base1 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut69 x t0 z.base0 z.base1 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
    · rcases z.fourth with t2|t2|t2
      · rcases z.shifted with t3|t3
        · exact cut63 x t0 z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 t3 z.base4 z.base5 z.base9 ri
        · rcases z.polar with t4|t4
          · exact cut70 x a101 t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 z.base3 t3 t4 z.base5 z.base9 ri rf
          · exact cut71 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base16 t2 t1 z.base3 t3 t4 z.base4 z.base5 z.base9 ri rf
      · rcases z.shifted with t3|t3
        · exact cut63 x t0 z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 t3 z.base4 z.base5 z.base9 ri
        · rcases z.polar with t4|t4
          · exact cut70 x a101 t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 z.base3 t3 t4 z.base5 z.base9 ri rf
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut72 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base16 t2 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut73 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut74 x t0 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut75 x t0 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
      · rcases z.shifted with t3|t3
        · exact cut63 x t0 z.base0 z.base1 z.base10 z.base13 z.base15 z.base16 z.base17 z.base3 t3 z.base4 z.base5 z.base9 ri
        · rcases z.polar with t4|t4
          · exact cut70 x a101 t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 z.base3 t3 t4 z.base5 z.base9 ri rf
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut76 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut73 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base16 z.base17 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut74 x t0 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut75 x t0 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
  · rcases z.first with t1|t1
    · rcases z.fourth with t2|t2|t2
      · rcases z.shifted with t3|t3
        · exact cut77 x a101 t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 t3 z.base5 z.base8 z.base9 ri
        · rcases z.polar with t4|t4
          · exact cut78 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 z.base3 t3 t4 z.base4 z.base5 z.base9 ri rf
          · exact cut79 x t0 z.base0 z.base1 z.base11 z.base12 z.base13 z.base16 t1 t2 z.base3 t3 t4 z.base4 z.base5 z.base9 ri
      · rcases z.shifted with t3|t3
        · exact cut77 x a101 t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 t3 z.base5 z.base8 z.base9 ri
        · rcases z.polar with t4|t4
          · exact cut78 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 z.base3 t3 t4 z.base4 z.base5 z.base9 ri rf
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut80 x t0 z.base0 z.base1 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut81 x t0 z.base0 z.base1 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut82 x t0 z.base0 z.base1 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut83 x t0 z.base0 z.base1 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
      · rcases z.shifted with t3|t3
        · exact cut77 x a101 t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 t3 z.base5 z.base8 z.base9 ri
        · rcases z.polar with t4|t4
          · exact cut78 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 z.base3 t3 t4 z.base4 z.base5 z.base9 ri rf
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut80 x t0 z.base0 z.base1 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut81 x t0 z.base0 z.base1 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut82 x t0 z.base0 z.base1 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut83 x t0 z.base0 z.base1 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
    · rcases z.fourth with t2|t2|t2
      · rcases z.shifted with t3|t3
        · exact cut77 x a101 t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 t3 z.base5 z.base8 z.base9 ri
        · rcases z.polar with t4|t4
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut84 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rd
            · exact cut85 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut86 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut87 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut88 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base16 t2 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut89 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base16 t2 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut90 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base16 t2 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut91 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base16 t2 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
      · rcases z.shifted with t3|t3
        · exact cut77 x a101 t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 t3 z.base5 z.base8 z.base9 ri
        · rcases z.polar with t4|t4
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut84 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rd
            · exact cut85 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut86 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut87 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut92 x t0 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut93 x t0 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut94 x t0 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut95 x t0 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
      · rcases z.shifted with t3|t3
        · exact cut77 x a101 t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 t3 z.base5 z.base8 z.base9 ri
        · rcases z.polar with t4|t4
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut84 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rd
            · exact cut85 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut86 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut87 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut92 x t0 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut93 x t0 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut94 x t0 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut95 x t0 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
  · rcases z.first with t1|t1
    · rcases z.fourth with t2|t2|t2
      · rcases z.shifted with t3|t3
        · exact cut96 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 t3 z.base4 z.base5 z.base8 z.base9 ri
        · rcases z.polar with t4|t4
          · exact cut97 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 z.base3 t3 t4 z.base4 z.base5 z.base9 ri rf
          · exact cut98 x t0 z.base0 z.base1 z.base11 z.base12 z.base13 z.base16 t1 t2 z.base3 t3 t4 z.base4 z.base5 z.base9 ri
      · rcases z.shifted with t3|t3
        · exact cut96 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 t3 z.base4 z.base5 z.base8 z.base9 ri
        · rcases z.polar with t4|t4
          · exact cut97 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 z.base3 t3 t4 z.base4 z.base5 z.base9 ri rf
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut99 x t0 z.base0 z.base1 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut100 x t0 z.base0 z.base1 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut101 x t0 z.base0 z.base1 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut102 x t0 z.base0 z.base1 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
      · rcases z.shifted with t3|t3
        · exact cut96 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 t3 z.base4 z.base5 z.base8 z.base9 ri
        · rcases z.polar with t4|t4
          · exact cut97 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 z.base3 t3 t4 z.base4 z.base5 z.base9 ri rf
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut99 x t0 z.base0 z.base1 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut100 x t0 z.base0 z.base1 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut101 x t0 z.base0 z.base1 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut102 x t0 z.base0 z.base1 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
    · rcases z.fourth with t2|t2|t2
      · rcases z.shifted with t3|t3
        · exact cut96 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 t3 z.base4 z.base5 z.base8 z.base9 ri
        · rcases z.polar with t4|t4
          · exact cut103 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 z.base3 t3 t4 z.base4 z.base5 z.base9 ri rf
          · exact cut104 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base16 t2 t1 z.base3 t3 t4 z.base4 z.base5 z.base9 ri rf
      · rcases z.shifted with t3|t3
        · exact cut96 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 t3 z.base4 z.base5 z.base8 z.base9 ri
        · rcases z.polar with t4|t4
          · exact cut103 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 z.base3 t3 t4 z.base4 z.base5 z.base9 ri rf
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut105 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base16 t2 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut106 x t0 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut107 x t0 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut108 x t0 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
      · rcases z.shifted with t3|t3
        · exact cut96 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base15 z.base16 z.base3 t3 z.base4 z.base5 z.base8 z.base9 ri
        · rcases z.polar with t4|t4
          · exact cut103 x t0 z.base0 z.base1 z.base10 z.base11 z.base13 z.base14 z.base15 z.base16 t1 z.base3 t3 t4 z.base4 z.base5 z.base9 ri rf
          · rcases z.price6410 with t5|t5|t5|t5|t5|t5
            · exact cut0 x a100 t5 z.base2 z.base4 z.base6 z.base7
            · exact cut1 x a100 z.base2 t5 z.base4 z.base5 z.base6 z.base7
            · exact cut109 x t0 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut106 x t0 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut107 x t0 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf
            · exact cut108 x t0 z.base0 z.base1 z.base10 z.base11 z.base12 z.base13 z.base14 z.base16 t1 t5 z.base3 t3 t4 z.base5 z.base9 ri rf

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.transportLossCutsNative6412
