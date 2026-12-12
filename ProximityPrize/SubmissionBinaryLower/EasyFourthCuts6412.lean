import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaTerminalPhysical
import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaTerminalEasyFourthRows
set_option Elab.async false
set_option maxHeartbeats 2800000
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.easyFourthCuts6412
def Aux100 (x : ℕ→ℚ) : Prop := 0≤x 1
def Aux101 (x : ℕ→ℚ) : Prop := x 2≤5544499
def Aux106 (x : ℕ→ℚ) : Prop := x 2≤5518542+2*x 6
def Aux102 (x : ℕ→ℚ) : Prop := 3*x 1+4*x 3≤1048575
def Aux105 (x : ℕ→ℚ) : Prop := 5513704-x 2≤4*x 4+2*x 5-2*x 6
def Aux107 (x : ℕ→ℚ) : Prop := 5405001≤x 2
def Aux109 (x : ℕ→ℚ) : Prop := x 2≤5535847
def Rlo3 (x : ℕ→ℚ) : Prop := (524288 : ℚ) + 4 * x 6 ≤ x 14 + x 10 + 3 * x 3
def Adaptive6419 (x : ℕ→ℚ) : Prop := 27262998-184*x 4-184*x 5+184*x 6-33*x 10-30*x 14-22*x 15-30*x 17+26*x 18-12*x 19≤0
private theorem close0 (x : ℕ→ℚ) (h0 : Aux100 x) (h1 : flatWronskian.Predicate13 x) (h2 : terminalEasyFourth.Predicate1 x) (h3 : terminalEasyFourth.Predicate3 x) (h4 : terminalEasyFourth.Predicate5 x) (h5 : terminalEasyFourth.Predicate6 x) : False := by
  unfold Aux100 at h0
  unfold flatWronskian.Predicate13 at h1
  unfold terminalEasyFourth.Predicate1 at h2
  unfold terminalEasyFourth.Predicate3 at h3
  unfold terminalEasyFourth.Predicate5 at h4
  unfold terminalEasyFourth.Predicate6 at h5
  linarith only [h0, h1, h2, h3, h4, h5]
private theorem close1 (x : ℕ→ℚ) (h0 : Aux100 x) (h1 : flatWronskian.Predicate18 x) (h2 : terminalEasyFourth.Predicate1 x) (h3 : terminalEasyFourth.Predicate3 x) (h4 : terminalEasyFourth.Predicate4 x) (h5 : terminalEasyFourth.Predicate5 x) (h6 : terminalEasyFourth.Predicate6 x) : False := by
  unfold Aux100 at h0
  unfold flatWronskian.Predicate18 at h1
  unfold terminalEasyFourth.Predicate1 at h2
  unfold terminalEasyFourth.Predicate3 at h3
  unfold terminalEasyFourth.Predicate4 at h4
  unfold terminalEasyFourth.Predicate5 at h5
  unfold terminalEasyFourth.Predicate6 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]
private theorem close2 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate19 x) (h1 : flatWronskianNative6412.Predicate13 x) (h2 : terminalEasyFourth.AdaptiveCut x) (h3 : terminalEasyFourth.Predicate0 x) (h4 : terminalEasyFourth.Predicate1 x) (h5 : terminalEasyFourth.Predicate11 x) (h6 : terminalEasyFourth.Predicate12 x) (h7 : terminalEasyFourth.Predicate13 x) (h8 : terminalEasyFourth.Predicate14 x) (h9 : terminalEasyFourth.Predicate16 x) (h10 : terminalEasyFourth.Predicate3 x) (h11 : terminalEasyFourth.Predicate4 x) (h12 : terminalEasyFourth.Predicate7 x) (h13 : terminalEasyFourth.Predicate8 x) (h14 : terminalEasyFourth.Predicate9 x) (h15 : terminalSmall.Predicate11 x) (h16 : terminalSmall.Predicate32 x) : False := by
  unfold flatWronskian.Predicate19 at h0
  unfold flatWronskianNative6412.Predicate13 at h1
  unfold terminalEasyFourth.AdaptiveCut at h2
  unfold terminalEasyFourth.Predicate0 at h3
  unfold terminalEasyFourth.Predicate1 at h4
  unfold terminalEasyFourth.Predicate11 at h5
  unfold terminalEasyFourth.Predicate12 at h6
  unfold terminalEasyFourth.Predicate13 at h7
  unfold terminalEasyFourth.Predicate14 at h8
  unfold terminalEasyFourth.Predicate16 at h9
  unfold terminalEasyFourth.Predicate3 at h10
  unfold terminalEasyFourth.Predicate4 at h11
  unfold terminalEasyFourth.Predicate7 at h12
  unfold terminalEasyFourth.Predicate8 at h13
  unfold terminalEasyFourth.Predicate9 at h14
  unfold terminalSmall.Predicate11 at h15
  unfold terminalSmall.Predicate32 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem close3 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate19 x) (h1 : flatWronskianNative6412.Predicate18 x) (h2 : terminalEasyFourth.AdaptiveCut x) (h3 : terminalEasyFourth.Predicate0 x) (h4 : terminalEasyFourth.Predicate1 x) (h5 : terminalEasyFourth.Predicate11 x) (h6 : terminalEasyFourth.Predicate12 x) (h7 : terminalEasyFourth.Predicate13 x) (h8 : terminalEasyFourth.Predicate14 x) (h9 : terminalEasyFourth.Predicate16 x) (h10 : terminalEasyFourth.Predicate3 x) (h11 : terminalEasyFourth.Predicate4 x) (h12 : terminalEasyFourth.Predicate7 x) (h13 : terminalEasyFourth.Predicate8 x) (h14 : terminalEasyFourth.Predicate9 x) (h15 : terminalSmall.Predicate11 x) (h16 : terminalSmall.Predicate32 x) : False := by
  unfold flatWronskian.Predicate19 at h0
  unfold flatWronskianNative6412.Predicate18 at h1
  unfold terminalEasyFourth.AdaptiveCut at h2
  unfold terminalEasyFourth.Predicate0 at h3
  unfold terminalEasyFourth.Predicate1 at h4
  unfold terminalEasyFourth.Predicate11 at h5
  unfold terminalEasyFourth.Predicate12 at h6
  unfold terminalEasyFourth.Predicate13 at h7
  unfold terminalEasyFourth.Predicate14 at h8
  unfold terminalEasyFourth.Predicate16 at h9
  unfold terminalEasyFourth.Predicate3 at h10
  unfold terminalEasyFourth.Predicate4 at h11
  unfold terminalEasyFourth.Predicate7 at h12
  unfold terminalEasyFourth.Predicate8 at h13
  unfold terminalEasyFourth.Predicate9 at h14
  unfold terminalSmall.Predicate11 at h15
  unfold terminalSmall.Predicate32 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem close4 (x : ℕ→ℚ) (h0 : Adaptive6419 x) (h1 : flatWronskianNative6412.Predicate19 x) (h2 : terminalEasyFourth.AdaptiveCut x) (h3 : terminalEasyFourth.Predicate0 x) (h4 : terminalEasyFourth.Predicate1 x) (h5 : terminalEasyFourth.Predicate11 x) (h6 : terminalEasyFourth.Predicate12 x) (h7 : terminalEasyFourth.Predicate13 x) (h8 : terminalEasyFourth.Predicate14 x) (h9 : terminalEasyFourth.Predicate16 x) (h10 : terminalEasyFourth.Predicate2 x) (h11 : terminalEasyFourth.Predicate4 x) (h12 : terminalEasyFourth.Predicate7 x) (h13 : terminalEasyFourth.Predicate8 x) (h14 : terminalEasyFourth.Predicate9 x) (h15 : terminalSmall.Predicate11 x) (h16 : terminalSmall.Predicate32 x) : False := by
  unfold Adaptive6419 at h0
  unfold flatWronskianNative6412.Predicate19 at h1
  unfold terminalEasyFourth.AdaptiveCut at h2
  unfold terminalEasyFourth.Predicate0 at h3
  unfold terminalEasyFourth.Predicate1 at h4
  unfold terminalEasyFourth.Predicate11 at h5
  unfold terminalEasyFourth.Predicate12 at h6
  unfold terminalEasyFourth.Predicate13 at h7
  unfold terminalEasyFourth.Predicate14 at h8
  unfold terminalEasyFourth.Predicate16 at h9
  unfold terminalEasyFourth.Predicate2 at h10
  unfold terminalEasyFourth.Predicate4 at h11
  unfold terminalEasyFourth.Predicate7 at h12
  unfold terminalEasyFourth.Predicate8 at h13
  unfold terminalEasyFourth.Predicate9 at h14
  unfold terminalSmall.Predicate11 at h15
  unfold terminalSmall.Predicate32 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem close5 (x : ℕ→ℚ) (h0 : Adaptive6419 x) (h1 : flatWronskianNative6412.Predicate20 x) (h2 : terminalEasyFourth.AdaptiveCut x) (h3 : terminalEasyFourth.Predicate0 x) (h4 : terminalEasyFourth.Predicate1 x) (h5 : terminalEasyFourth.Predicate11 x) (h6 : terminalEasyFourth.Predicate12 x) (h7 : terminalEasyFourth.Predicate13 x) (h8 : terminalEasyFourth.Predicate14 x) (h9 : terminalEasyFourth.Predicate15 x) (h10 : terminalEasyFourth.Predicate16 x) (h11 : terminalEasyFourth.Predicate2 x) (h12 : terminalEasyFourth.Predicate4 x) (h13 : terminalEasyFourth.Predicate8 x) (h14 : terminalEasyFourth.Predicate9 x) (h15 : terminalSmall.Predicate32 x) : False := by
  unfold Adaptive6419 at h0
  unfold flatWronskianNative6412.Predicate20 at h1
  unfold terminalEasyFourth.AdaptiveCut at h2
  unfold terminalEasyFourth.Predicate0 at h3
  unfold terminalEasyFourth.Predicate1 at h4
  unfold terminalEasyFourth.Predicate11 at h5
  unfold terminalEasyFourth.Predicate12 at h6
  unfold terminalEasyFourth.Predicate13 at h7
  unfold terminalEasyFourth.Predicate14 at h8
  unfold terminalEasyFourth.Predicate15 at h9
  unfold terminalEasyFourth.Predicate16 at h10
  unfold terminalEasyFourth.Predicate2 at h11
  unfold terminalEasyFourth.Predicate4 at h12
  unfold terminalEasyFourth.Predicate8 at h13
  unfold terminalEasyFourth.Predicate9 at h14
  unfold terminalSmall.Predicate32 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem close6 (x : ℕ→ℚ) (h0 : Adaptive6419 x) (h1 : flatWronskianNative6412.Predicate21 x) (h2 : terminalEasyFourth.AdaptiveCut x) (h3 : terminalEasyFourth.Predicate0 x) (h4 : terminalEasyFourth.Predicate1 x) (h5 : terminalEasyFourth.Predicate11 x) (h6 : terminalEasyFourth.Predicate12 x) (h7 : terminalEasyFourth.Predicate13 x) (h8 : terminalEasyFourth.Predicate14 x) (h9 : terminalEasyFourth.Predicate15 x) (h10 : terminalEasyFourth.Predicate16 x) (h11 : terminalEasyFourth.Predicate2 x) (h12 : terminalEasyFourth.Predicate4 x) (h13 : terminalEasyFourth.Predicate8 x) (h14 : terminalEasyFourth.Predicate9 x) (h15 : terminalSmall.Predicate32 x) : False := by
  unfold Adaptive6419 at h0
  unfold flatWronskianNative6412.Predicate21 at h1
  unfold terminalEasyFourth.AdaptiveCut at h2
  unfold terminalEasyFourth.Predicate0 at h3
  unfold terminalEasyFourth.Predicate1 at h4
  unfold terminalEasyFourth.Predicate11 at h5
  unfold terminalEasyFourth.Predicate12 at h6
  unfold terminalEasyFourth.Predicate13 at h7
  unfold terminalEasyFourth.Predicate14 at h8
  unfold terminalEasyFourth.Predicate15 at h9
  unfold terminalEasyFourth.Predicate16 at h10
  unfold terminalEasyFourth.Predicate2 at h11
  unfold terminalEasyFourth.Predicate4 at h12
  unfold terminalEasyFourth.Predicate8 at h13
  unfold terminalEasyFourth.Predicate9 at h14
  unfold terminalSmall.Predicate32 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem close7 (x : ℕ→ℚ) (h0 : Adaptive6419 x) (h1 : flatWronskianNative6412.Predicate22 x) (h2 : terminalEasyFourth.AdaptiveCut x) (h3 : terminalEasyFourth.Predicate0 x) (h4 : terminalEasyFourth.Predicate1 x) (h5 : terminalEasyFourth.Predicate11 x) (h6 : terminalEasyFourth.Predicate12 x) (h7 : terminalEasyFourth.Predicate13 x) (h8 : terminalEasyFourth.Predicate14 x) (h9 : terminalEasyFourth.Predicate15 x) (h10 : terminalEasyFourth.Predicate16 x) (h11 : terminalEasyFourth.Predicate2 x) (h12 : terminalEasyFourth.Predicate4 x) (h13 : terminalEasyFourth.Predicate8 x) (h14 : terminalEasyFourth.Predicate9 x) (h15 : terminalSmall.Predicate32 x) : False := by
  unfold Adaptive6419 at h0
  unfold flatWronskianNative6412.Predicate22 at h1
  unfold terminalEasyFourth.AdaptiveCut at h2
  unfold terminalEasyFourth.Predicate0 at h3
  unfold terminalEasyFourth.Predicate1 at h4
  unfold terminalEasyFourth.Predicate11 at h5
  unfold terminalEasyFourth.Predicate12 at h6
  unfold terminalEasyFourth.Predicate13 at h7
  unfold terminalEasyFourth.Predicate14 at h8
  unfold terminalEasyFourth.Predicate15 at h9
  unfold terminalEasyFourth.Predicate16 at h10
  unfold terminalEasyFourth.Predicate2 at h11
  unfold terminalEasyFourth.Predicate4 at h12
  unfold terminalEasyFourth.Predicate8 at h13
  unfold terminalEasyFourth.Predicate9 at h14
  unfold terminalSmall.Predicate32 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem close8 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate20 x) (h1 : flatWronskianNative6412.Predicate13 x) (h2 : terminalEasyFourth.AdaptiveCut x) (h3 : terminalEasyFourth.Predicate0 x) (h4 : terminalEasyFourth.Predicate1 x) (h5 : terminalEasyFourth.Predicate11 x) (h6 : terminalEasyFourth.Predicate12 x) (h7 : terminalEasyFourth.Predicate13 x) (h8 : terminalEasyFourth.Predicate14 x) (h9 : terminalEasyFourth.Predicate16 x) (h10 : terminalEasyFourth.Predicate3 x) (h11 : terminalEasyFourth.Predicate4 x) (h12 : terminalEasyFourth.Predicate7 x) (h13 : terminalEasyFourth.Predicate8 x) (h14 : terminalEasyFourth.Predicate9 x) (h15 : terminalSmall.Predicate11 x) (h16 : terminalSmall.Predicate32 x) : False := by
  unfold flatWronskian.Predicate20 at h0
  unfold flatWronskianNative6412.Predicate13 at h1
  unfold terminalEasyFourth.AdaptiveCut at h2
  unfold terminalEasyFourth.Predicate0 at h3
  unfold terminalEasyFourth.Predicate1 at h4
  unfold terminalEasyFourth.Predicate11 at h5
  unfold terminalEasyFourth.Predicate12 at h6
  unfold terminalEasyFourth.Predicate13 at h7
  unfold terminalEasyFourth.Predicate14 at h8
  unfold terminalEasyFourth.Predicate16 at h9
  unfold terminalEasyFourth.Predicate3 at h10
  unfold terminalEasyFourth.Predicate4 at h11
  unfold terminalEasyFourth.Predicate7 at h12
  unfold terminalEasyFourth.Predicate8 at h13
  unfold terminalEasyFourth.Predicate9 at h14
  unfold terminalSmall.Predicate11 at h15
  unfold terminalSmall.Predicate32 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem close9 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate20 x) (h1 : flatWronskianNative6412.Predicate18 x) (h2 : terminalEasyFourth.AdaptiveCut x) (h3 : terminalEasyFourth.Predicate0 x) (h4 : terminalEasyFourth.Predicate1 x) (h5 : terminalEasyFourth.Predicate11 x) (h6 : terminalEasyFourth.Predicate12 x) (h7 : terminalEasyFourth.Predicate13 x) (h8 : terminalEasyFourth.Predicate14 x) (h9 : terminalEasyFourth.Predicate16 x) (h10 : terminalEasyFourth.Predicate3 x) (h11 : terminalEasyFourth.Predicate4 x) (h12 : terminalEasyFourth.Predicate7 x) (h13 : terminalEasyFourth.Predicate8 x) (h14 : terminalEasyFourth.Predicate9 x) (h15 : terminalSmall.Predicate11 x) (h16 : terminalSmall.Predicate32 x) : False := by
  unfold flatWronskian.Predicate20 at h0
  unfold flatWronskianNative6412.Predicate18 at h1
  unfold terminalEasyFourth.AdaptiveCut at h2
  unfold terminalEasyFourth.Predicate0 at h3
  unfold terminalEasyFourth.Predicate1 at h4
  unfold terminalEasyFourth.Predicate11 at h5
  unfold terminalEasyFourth.Predicate12 at h6
  unfold terminalEasyFourth.Predicate13 at h7
  unfold terminalEasyFourth.Predicate14 at h8
  unfold terminalEasyFourth.Predicate16 at h9
  unfold terminalEasyFourth.Predicate3 at h10
  unfold terminalEasyFourth.Predicate4 at h11
  unfold terminalEasyFourth.Predicate7 at h12
  unfold terminalEasyFourth.Predicate8 at h13
  unfold terminalEasyFourth.Predicate9 at h14
  unfold terminalSmall.Predicate11 at h15
  unfold terminalSmall.Predicate32 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem close10 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate21 x) (h1 : flatWronskianNative6412.Predicate13 x) (h2 : terminalEasyFourth.AdaptiveCut x) (h3 : terminalEasyFourth.Predicate0 x) (h4 : terminalEasyFourth.Predicate1 x) (h5 : terminalEasyFourth.Predicate11 x) (h6 : terminalEasyFourth.Predicate12 x) (h7 : terminalEasyFourth.Predicate13 x) (h8 : terminalEasyFourth.Predicate14 x) (h9 : terminalEasyFourth.Predicate15 x) (h10 : terminalEasyFourth.Predicate16 x) (h11 : terminalEasyFourth.Predicate3 x) (h12 : terminalEasyFourth.Predicate4 x) (h13 : terminalEasyFourth.Predicate8 x) (h14 : terminalEasyFourth.Predicate9 x) (h15 : terminalSmall.Predicate32 x) : False := by
  unfold flatWronskian.Predicate21 at h0
  unfold flatWronskianNative6412.Predicate13 at h1
  unfold terminalEasyFourth.AdaptiveCut at h2
  unfold terminalEasyFourth.Predicate0 at h3
  unfold terminalEasyFourth.Predicate1 at h4
  unfold terminalEasyFourth.Predicate11 at h5
  unfold terminalEasyFourth.Predicate12 at h6
  unfold terminalEasyFourth.Predicate13 at h7
  unfold terminalEasyFourth.Predicate14 at h8
  unfold terminalEasyFourth.Predicate15 at h9
  unfold terminalEasyFourth.Predicate16 at h10
  unfold terminalEasyFourth.Predicate3 at h11
  unfold terminalEasyFourth.Predicate4 at h12
  unfold terminalEasyFourth.Predicate8 at h13
  unfold terminalEasyFourth.Predicate9 at h14
  unfold terminalSmall.Predicate32 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem close11 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate21 x) (h1 : flatWronskianNative6412.Predicate18 x) (h2 : terminalEasyFourth.AdaptiveCut x) (h3 : terminalEasyFourth.Predicate0 x) (h4 : terminalEasyFourth.Predicate1 x) (h5 : terminalEasyFourth.Predicate11 x) (h6 : terminalEasyFourth.Predicate12 x) (h7 : terminalEasyFourth.Predicate13 x) (h8 : terminalEasyFourth.Predicate14 x) (h9 : terminalEasyFourth.Predicate15 x) (h10 : terminalEasyFourth.Predicate16 x) (h11 : terminalEasyFourth.Predicate3 x) (h12 : terminalEasyFourth.Predicate4 x) (h13 : terminalEasyFourth.Predicate8 x) (h14 : terminalEasyFourth.Predicate9 x) (h15 : terminalSmall.Predicate32 x) : False := by
  unfold flatWronskian.Predicate21 at h0
  unfold flatWronskianNative6412.Predicate18 at h1
  unfold terminalEasyFourth.AdaptiveCut at h2
  unfold terminalEasyFourth.Predicate0 at h3
  unfold terminalEasyFourth.Predicate1 at h4
  unfold terminalEasyFourth.Predicate11 at h5
  unfold terminalEasyFourth.Predicate12 at h6
  unfold terminalEasyFourth.Predicate13 at h7
  unfold terminalEasyFourth.Predicate14 at h8
  unfold terminalEasyFourth.Predicate15 at h9
  unfold terminalEasyFourth.Predicate16 at h10
  unfold terminalEasyFourth.Predicate3 at h11
  unfold terminalEasyFourth.Predicate4 at h12
  unfold terminalEasyFourth.Predicate8 at h13
  unfold terminalEasyFourth.Predicate9 at h14
  unfold terminalSmall.Predicate32 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem close12 (x : ℕ→ℚ) (h0 : Adaptive6419 x) (h1 : flatWronskianNative6412.Predicate19 x) (h2 : terminalEasyFourth.AdaptiveCut x) (h3 : terminalEasyFourth.Predicate0 x) (h4 : terminalEasyFourth.Predicate1 x) (h5 : terminalEasyFourth.Predicate11 x) (h6 : terminalEasyFourth.Predicate12 x) (h7 : terminalEasyFourth.Predicate13 x) (h8 : terminalEasyFourth.Predicate14 x) (h9 : terminalEasyFourth.Predicate15 x) (h10 : terminalEasyFourth.Predicate16 x) (h11 : terminalEasyFourth.Predicate2 x) (h12 : terminalEasyFourth.Predicate4 x) (h13 : terminalEasyFourth.Predicate8 x) (h14 : terminalEasyFourth.Predicate9 x) (h15 : terminalSmall.Predicate32 x) : False := by
  unfold Adaptive6419 at h0
  unfold flatWronskianNative6412.Predicate19 at h1
  unfold terminalEasyFourth.AdaptiveCut at h2
  unfold terminalEasyFourth.Predicate0 at h3
  unfold terminalEasyFourth.Predicate1 at h4
  unfold terminalEasyFourth.Predicate11 at h5
  unfold terminalEasyFourth.Predicate12 at h6
  unfold terminalEasyFourth.Predicate13 at h7
  unfold terminalEasyFourth.Predicate14 at h8
  unfold terminalEasyFourth.Predicate15 at h9
  unfold terminalEasyFourth.Predicate16 at h10
  unfold terminalEasyFourth.Predicate2 at h11
  unfold terminalEasyFourth.Predicate4 at h12
  unfold terminalEasyFourth.Predicate8 at h13
  unfold terminalEasyFourth.Predicate9 at h14
  unfold terminalSmall.Predicate32 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem close13 (x : ℕ→ℚ) (h0 : Adaptive6419 x) (h1 : flatWronskianNative6412.Predicate20 x) (h2 : terminalEasyFourth.AdaptiveCut x) (h3 : terminalEasyFourth.Predicate0 x) (h4 : terminalEasyFourth.Predicate1 x) (h5 : terminalEasyFourth.Predicate11 x) (h6 : terminalEasyFourth.Predicate12 x) (h7 : terminalEasyFourth.Predicate13 x) (h8 : terminalEasyFourth.Predicate14 x) (h9 : terminalEasyFourth.Predicate16 x) (h10 : terminalEasyFourth.Predicate2 x) (h11 : terminalEasyFourth.Predicate4 x) (h12 : terminalEasyFourth.Predicate7 x) (h13 : terminalEasyFourth.Predicate8 x) (h14 : terminalEasyFourth.Predicate9 x) (h15 : terminalSmall.Predicate11 x) (h16 : terminalSmall.Predicate32 x) : False := by
  unfold Adaptive6419 at h0
  unfold flatWronskianNative6412.Predicate20 at h1
  unfold terminalEasyFourth.AdaptiveCut at h2
  unfold terminalEasyFourth.Predicate0 at h3
  unfold terminalEasyFourth.Predicate1 at h4
  unfold terminalEasyFourth.Predicate11 at h5
  unfold terminalEasyFourth.Predicate12 at h6
  unfold terminalEasyFourth.Predicate13 at h7
  unfold terminalEasyFourth.Predicate14 at h8
  unfold terminalEasyFourth.Predicate16 at h9
  unfold terminalEasyFourth.Predicate2 at h10
  unfold terminalEasyFourth.Predicate4 at h11
  unfold terminalEasyFourth.Predicate7 at h12
  unfold terminalEasyFourth.Predicate8 at h13
  unfold terminalEasyFourth.Predicate9 at h14
  unfold terminalSmall.Predicate11 at h15
  unfold terminalSmall.Predicate32 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem close14 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate22 x) (h1 : flatWronskianNative6412.Predicate13 x) (h2 : terminalEasyFourth.AdaptiveCut x) (h3 : terminalEasyFourth.Predicate1 x) (h4 : terminalEasyFourth.Predicate11 x) (h5 : terminalEasyFourth.Predicate12 x) (h6 : terminalEasyFourth.Predicate13 x) (h7 : terminalEasyFourth.Predicate14 x) (h8 : terminalEasyFourth.Predicate16 x) (h9 : terminalEasyFourth.Predicate3 x) (h10 : terminalEasyFourth.Predicate4 x) (h11 : terminalEasyFourth.Predicate5 x) (h12 : terminalEasyFourth.Predicate6 x) (h13 : terminalEasyFourth.Predicate7 x) (h14 : terminalEasyFourth.Predicate8 x) (h15 : terminalEasyFourth.Predicate9 x) (h16 : terminalSmall.Predicate11 x) (h17 : terminalSmall.Predicate32 x) : False := by
  unfold flatWronskian.Predicate22 at h0
  unfold flatWronskianNative6412.Predicate13 at h1
  unfold terminalEasyFourth.AdaptiveCut at h2
  unfold terminalEasyFourth.Predicate1 at h3
  unfold terminalEasyFourth.Predicate11 at h4
  unfold terminalEasyFourth.Predicate12 at h5
  unfold terminalEasyFourth.Predicate13 at h6
  unfold terminalEasyFourth.Predicate14 at h7
  unfold terminalEasyFourth.Predicate16 at h8
  unfold terminalEasyFourth.Predicate3 at h9
  unfold terminalEasyFourth.Predicate4 at h10
  unfold terminalEasyFourth.Predicate5 at h11
  unfold terminalEasyFourth.Predicate6 at h12
  unfold terminalEasyFourth.Predicate7 at h13
  unfold terminalEasyFourth.Predicate8 at h14
  unfold terminalEasyFourth.Predicate9 at h15
  unfold terminalSmall.Predicate11 at h16
  unfold terminalSmall.Predicate32 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem close15 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate22 x) (h1 : flatWronskianNative6412.Predicate18 x) (h2 : terminalEasyFourth.AdaptiveCut x) (h3 : terminalEasyFourth.Predicate1 x) (h4 : terminalEasyFourth.Predicate11 x) (h5 : terminalEasyFourth.Predicate12 x) (h6 : terminalEasyFourth.Predicate14 x) (h7 : terminalEasyFourth.Predicate16 x) (h8 : terminalEasyFourth.Predicate17 x) (h9 : terminalEasyFourth.Predicate3 x) (h10 : terminalEasyFourth.Predicate4 x) (h11 : terminalEasyFourth.Predicate5 x) (h12 : terminalEasyFourth.Predicate6 x) (h13 : terminalEasyFourth.Predicate7 x) (h14 : terminalSmall.Predicate11 x) (h15 : terminalSmall.Predicate32 x) : False := by
  unfold flatWronskian.Predicate22 at h0
  unfold flatWronskianNative6412.Predicate18 at h1
  unfold terminalEasyFourth.AdaptiveCut at h2
  unfold terminalEasyFourth.Predicate1 at h3
  unfold terminalEasyFourth.Predicate11 at h4
  unfold terminalEasyFourth.Predicate12 at h5
  unfold terminalEasyFourth.Predicate14 at h6
  unfold terminalEasyFourth.Predicate16 at h7
  unfold terminalEasyFourth.Predicate17 at h8
  unfold terminalEasyFourth.Predicate3 at h9
  unfold terminalEasyFourth.Predicate4 at h10
  unfold terminalEasyFourth.Predicate5 at h11
  unfold terminalEasyFourth.Predicate6 at h12
  unfold terminalEasyFourth.Predicate7 at h13
  unfold terminalSmall.Predicate11 at h14
  unfold terminalSmall.Predicate32 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem close16 (x : ℕ→ℚ) (h0 : Adaptive6419 x) (h1 : flatWronskianNative6412.Predicate21 x) (h2 : terminalEasyFourth.AdaptiveCut x) (h3 : terminalEasyFourth.Predicate0 x) (h4 : terminalEasyFourth.Predicate1 x) (h5 : terminalEasyFourth.Predicate11 x) (h6 : terminalEasyFourth.Predicate12 x) (h7 : terminalEasyFourth.Predicate13 x) (h8 : terminalEasyFourth.Predicate14 x) (h9 : terminalEasyFourth.Predicate16 x) (h10 : terminalEasyFourth.Predicate2 x) (h11 : terminalEasyFourth.Predicate4 x) (h12 : terminalEasyFourth.Predicate7 x) (h13 : terminalEasyFourth.Predicate8 x) (h14 : terminalEasyFourth.Predicate9 x) (h15 : terminalSmall.Predicate11 x) (h16 : terminalSmall.Predicate32 x) : False := by
  unfold Adaptive6419 at h0
  unfold flatWronskianNative6412.Predicate21 at h1
  unfold terminalEasyFourth.AdaptiveCut at h2
  unfold terminalEasyFourth.Predicate0 at h3
  unfold terminalEasyFourth.Predicate1 at h4
  unfold terminalEasyFourth.Predicate11 at h5
  unfold terminalEasyFourth.Predicate12 at h6
  unfold terminalEasyFourth.Predicate13 at h7
  unfold terminalEasyFourth.Predicate14 at h8
  unfold terminalEasyFourth.Predicate16 at h9
  unfold terminalEasyFourth.Predicate2 at h10
  unfold terminalEasyFourth.Predicate4 at h11
  unfold terminalEasyFourth.Predicate7 at h12
  unfold terminalEasyFourth.Predicate8 at h13
  unfold terminalEasyFourth.Predicate9 at h14
  unfold terminalSmall.Predicate11 at h15
  unfold terminalSmall.Predicate32 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem close17 (x : ℕ→ℚ) (h0 : Adaptive6419 x) (h1 : flatWronskianNative6412.Predicate22 x) (h2 : terminalEasyFourth.AdaptiveCut x) (h3 : terminalEasyFourth.Predicate0 x) (h4 : terminalEasyFourth.Predicate1 x) (h5 : terminalEasyFourth.Predicate11 x) (h6 : terminalEasyFourth.Predicate12 x) (h7 : terminalEasyFourth.Predicate13 x) (h8 : terminalEasyFourth.Predicate14 x) (h9 : terminalEasyFourth.Predicate16 x) (h10 : terminalEasyFourth.Predicate2 x) (h11 : terminalEasyFourth.Predicate4 x) (h12 : terminalEasyFourth.Predicate7 x) (h13 : terminalEasyFourth.Predicate8 x) (h14 : terminalEasyFourth.Predicate9 x) (h15 : terminalSmall.Predicate11 x) (h16 : terminalSmall.Predicate32 x) : False := by
  unfold Adaptive6419 at h0
  unfold flatWronskianNative6412.Predicate22 at h1
  unfold terminalEasyFourth.AdaptiveCut at h2
  unfold terminalEasyFourth.Predicate0 at h3
  unfold terminalEasyFourth.Predicate1 at h4
  unfold terminalEasyFourth.Predicate11 at h5
  unfold terminalEasyFourth.Predicate12 at h6
  unfold terminalEasyFourth.Predicate13 at h7
  unfold terminalEasyFourth.Predicate14 at h8
  unfold terminalEasyFourth.Predicate16 at h9
  unfold terminalEasyFourth.Predicate2 at h10
  unfold terminalEasyFourth.Predicate4 at h11
  unfold terminalEasyFourth.Predicate7 at h12
  unfold terminalEasyFourth.Predicate8 at h13
  unfold terminalEasyFourth.Predicate9 at h14
  unfold terminalSmall.Predicate11 at h15
  unfold terminalSmall.Predicate32 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem close18 (x : ℕ→ℚ) (h0 : Adaptive6419 x) (h1 : terminalEasyFourth.AdaptiveCut x) (h2 : terminalEasyFourth.Predicate1 x) (h3 : terminalEasyFourth.Predicate12 x) (h4 : terminalEasyFourth.Predicate13 x) (h5 : terminalEasyFourth.Predicate15 x) (h6 : terminalEasyFourth.Predicate16 x) (h7 : terminalEasyFourth.Predicate27 x) (h8 : terminalEasyFourth.Predicate3 x) (h9 : terminalEasyFourth.Predicate5 x) (h10 : terminalEasyFourth.Predicate6 x) (h11 : terminalEasyFourth.Predicate8 x) (h12 : terminalEasyFourth.Predicate9 x) (h13 : terminalSmall.Predicate19 x) : False := by
  unfold Adaptive6419 at h0
  unfold terminalEasyFourth.AdaptiveCut at h1
  unfold terminalEasyFourth.Predicate1 at h2
  unfold terminalEasyFourth.Predicate12 at h3
  unfold terminalEasyFourth.Predicate13 at h4
  unfold terminalEasyFourth.Predicate15 at h5
  unfold terminalEasyFourth.Predicate16 at h6
  unfold terminalEasyFourth.Predicate27 at h7
  unfold terminalEasyFourth.Predicate3 at h8
  unfold terminalEasyFourth.Predicate5 at h9
  unfold terminalEasyFourth.Predicate6 at h10
  unfold terminalEasyFourth.Predicate8 at h11
  unfold terminalEasyFourth.Predicate9 at h12
  unfold terminalSmall.Predicate19 at h13
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
private theorem close19 (x : ℕ→ℚ) (h0 : Aux100 x) (h1 : terminalEasyFourth.Predicate1 x) (h2 : terminalEasyFourth.Predicate3 x) (h3 : terminalEasyFourth.Predicate4 x) (h4 : terminalEasyFourth.Predicate5 x) (h5 : terminalEasyFourth.Predicate6 x) (h6 : terminalSmall.Predicate25 x) : False := by
  unfold Aux100 at h0
  unfold terminalEasyFourth.Predicate1 at h1
  unfold terminalEasyFourth.Predicate3 at h2
  unfold terminalEasyFourth.Predicate4 at h3
  unfold terminalEasyFourth.Predicate5 at h4
  unfold terminalEasyFourth.Predicate6 at h5
  unfold terminalSmall.Predicate25 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]
private theorem close20 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate13 x) (h1 : terminalEasyFourth.AdaptiveCut x) (h2 : terminalEasyFourth.Predicate1 x) (h3 : terminalEasyFourth.Predicate10 x) (h4 : terminalEasyFourth.Predicate11 x) (h5 : terminalEasyFourth.Predicate12 x) (h6 : terminalEasyFourth.Predicate13 x) (h7 : terminalEasyFourth.Predicate14 x) (h8 : terminalEasyFourth.Predicate16 x) (h9 : terminalEasyFourth.Predicate3 x) (h10 : terminalEasyFourth.Predicate4 x) (h11 : terminalEasyFourth.Predicate5 x) (h12 : terminalEasyFourth.Predicate6 x) (h13 : terminalEasyFourth.Predicate7 x) (h14 : terminalEasyFourth.Predicate8 x) (h15 : terminalEasyFourth.Predicate9 x) (h16 : terminalSmall.Predicate11 x) (h17 : terminalSmall.Predicate26 x) (h18 : terminalSmall.Predicate33 x) : False := by
  unfold flatWronskianNative6412.Predicate13 at h0
  unfold terminalEasyFourth.AdaptiveCut at h1
  unfold terminalEasyFourth.Predicate1 at h2
  unfold terminalEasyFourth.Predicate10 at h3
  unfold terminalEasyFourth.Predicate11 at h4
  unfold terminalEasyFourth.Predicate12 at h5
  unfold terminalEasyFourth.Predicate13 at h6
  unfold terminalEasyFourth.Predicate14 at h7
  unfold terminalEasyFourth.Predicate16 at h8
  unfold terminalEasyFourth.Predicate3 at h9
  unfold terminalEasyFourth.Predicate4 at h10
  unfold terminalEasyFourth.Predicate5 at h11
  unfold terminalEasyFourth.Predicate6 at h12
  unfold terminalEasyFourth.Predicate7 at h13
  unfold terminalEasyFourth.Predicate8 at h14
  unfold terminalEasyFourth.Predicate9 at h15
  unfold terminalSmall.Predicate11 at h16
  unfold terminalSmall.Predicate26 at h17
  unfold terminalSmall.Predicate33 at h18
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private theorem close21 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate13 x) (h1 : terminalEasyFourth.AdaptiveCut x) (h2 : terminalEasyFourth.Predicate0 x) (h3 : terminalEasyFourth.Predicate1 x) (h4 : terminalEasyFourth.Predicate10 x) (h5 : terminalEasyFourth.Predicate11 x) (h6 : terminalEasyFourth.Predicate12 x) (h7 : terminalEasyFourth.Predicate14 x) (h8 : terminalEasyFourth.Predicate16 x) (h9 : terminalEasyFourth.Predicate17 x) (h10 : terminalEasyFourth.Predicate3 x) (h11 : terminalEasyFourth.Predicate4 x) (h12 : terminalEasyFourth.Predicate7 x) (h13 : terminalSmall.Predicate11 x) (h14 : terminalSmall.Predicate27 x) (h15 : terminalSmall.Predicate33 x) : False := by
  unfold flatWronskianNative6412.Predicate13 at h0
  unfold terminalEasyFourth.AdaptiveCut at h1
  unfold terminalEasyFourth.Predicate0 at h2
  unfold terminalEasyFourth.Predicate1 at h3
  unfold terminalEasyFourth.Predicate10 at h4
  unfold terminalEasyFourth.Predicate11 at h5
  unfold terminalEasyFourth.Predicate12 at h6
  unfold terminalEasyFourth.Predicate14 at h7
  unfold terminalEasyFourth.Predicate16 at h8
  unfold terminalEasyFourth.Predicate17 at h9
  unfold terminalEasyFourth.Predicate3 at h10
  unfold terminalEasyFourth.Predicate4 at h11
  unfold terminalEasyFourth.Predicate7 at h12
  unfold terminalSmall.Predicate11 at h13
  unfold terminalSmall.Predicate27 at h14
  unfold terminalSmall.Predicate33 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem close22 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate13 x) (h1 : terminalEasyFourth.AdaptiveCut x) (h2 : terminalEasyFourth.Predicate0 x) (h3 : terminalEasyFourth.Predicate1 x) (h4 : terminalEasyFourth.Predicate10 x) (h5 : terminalEasyFourth.Predicate11 x) (h6 : terminalEasyFourth.Predicate12 x) (h7 : terminalEasyFourth.Predicate13 x) (h8 : terminalEasyFourth.Predicate14 x) (h9 : terminalEasyFourth.Predicate15 x) (h10 : terminalEasyFourth.Predicate16 x) (h11 : terminalEasyFourth.Predicate3 x) (h12 : terminalEasyFourth.Predicate4 x) (h13 : terminalEasyFourth.Predicate8 x) (h14 : terminalEasyFourth.Predicate9 x) (h15 : terminalSmall.Predicate11 x) (h16 : terminalSmall.Predicate28 x) (h17 : terminalSmall.Predicate33 x) : False := by
  unfold flatWronskianNative6412.Predicate13 at h0
  unfold terminalEasyFourth.AdaptiveCut at h1
  unfold terminalEasyFourth.Predicate0 at h2
  unfold terminalEasyFourth.Predicate1 at h3
  unfold terminalEasyFourth.Predicate10 at h4
  unfold terminalEasyFourth.Predicate11 at h5
  unfold terminalEasyFourth.Predicate12 at h6
  unfold terminalEasyFourth.Predicate13 at h7
  unfold terminalEasyFourth.Predicate14 at h8
  unfold terminalEasyFourth.Predicate15 at h9
  unfold terminalEasyFourth.Predicate16 at h10
  unfold terminalEasyFourth.Predicate3 at h11
  unfold terminalEasyFourth.Predicate4 at h12
  unfold terminalEasyFourth.Predicate8 at h13
  unfold terminalEasyFourth.Predicate9 at h14
  unfold terminalSmall.Predicate11 at h15
  unfold terminalSmall.Predicate28 at h16
  unfold terminalSmall.Predicate33 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem close23 (x : ℕ→ℚ) (h0 : flatWronskianNative6412.Predicate13 x) (h1 : terminalEasyFourth.AdaptiveCut x) (h2 : terminalEasyFourth.Predicate0 x) (h3 : terminalEasyFourth.Predicate1 x) (h4 : terminalEasyFourth.Predicate10 x) (h5 : terminalEasyFourth.Predicate11 x) (h6 : terminalEasyFourth.Predicate12 x) (h7 : terminalEasyFourth.Predicate13 x) (h8 : terminalEasyFourth.Predicate14 x) (h9 : terminalEasyFourth.Predicate15 x) (h10 : terminalEasyFourth.Predicate16 x) (h11 : terminalEasyFourth.Predicate3 x) (h12 : terminalEasyFourth.Predicate4 x) (h13 : terminalEasyFourth.Predicate8 x) (h14 : terminalEasyFourth.Predicate9 x) (h15 : terminalSmall.Predicate11 x) (h16 : terminalSmall.Predicate29 x) (h17 : terminalSmall.Predicate33 x) : False := by
  unfold flatWronskianNative6412.Predicate13 at h0
  unfold terminalEasyFourth.AdaptiveCut at h1
  unfold terminalEasyFourth.Predicate0 at h2
  unfold terminalEasyFourth.Predicate1 at h3
  unfold terminalEasyFourth.Predicate10 at h4
  unfold terminalEasyFourth.Predicate11 at h5
  unfold terminalEasyFourth.Predicate12 at h6
  unfold terminalEasyFourth.Predicate13 at h7
  unfold terminalEasyFourth.Predicate14 at h8
  unfold terminalEasyFourth.Predicate15 at h9
  unfold terminalEasyFourth.Predicate16 at h10
  unfold terminalEasyFourth.Predicate3 at h11
  unfold terminalEasyFourth.Predicate4 at h12
  unfold terminalEasyFourth.Predicate8 at h13
  unfold terminalEasyFourth.Predicate9 at h14
  unfold terminalSmall.Predicate11 at h15
  unfold terminalSmall.Predicate29 at h16
  unfold terminalSmall.Predicate33 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem close24 (x : ℕ→ℚ) (h0 : Aux100 x) (h1 : Aux101 x) (h2 : flatWronskian.Predicate18 x) (h3 : terminalEasyFourth.Predicate1 x) (h4 : terminalEasyFourth.Predicate3 x) (h5 : terminalEasyFourth.Predicate5 x) (h6 : terminalEasyFourth.Predicate6 x) : False := by
  unfold Aux100 at h0
  unfold Aux101 at h1
  unfold flatWronskian.Predicate18 at h2
  unfold terminalEasyFourth.Predicate1 at h3
  unfold terminalEasyFourth.Predicate3 at h4
  unfold terminalEasyFourth.Predicate5 at h5
  unfold terminalEasyFourth.Predicate6 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]
private theorem close25 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate19 x) (h1 : flatWronskianNative6412.Predicate18 x) (h2 : terminalEasyFourth.AdaptiveCut x) (h3 : terminalEasyFourth.Predicate0 x) (h4 : terminalEasyFourth.Predicate1 x) (h5 : terminalEasyFourth.Predicate10 x) (h6 : terminalEasyFourth.Predicate11 x) (h7 : terminalEasyFourth.Predicate12 x) (h8 : terminalEasyFourth.Predicate13 x) (h9 : terminalEasyFourth.Predicate14 x) (h10 : terminalEasyFourth.Predicate15 x) (h11 : terminalEasyFourth.Predicate16 x) (h12 : terminalEasyFourth.Predicate3 x) (h13 : terminalEasyFourth.Predicate4 x) (h14 : terminalEasyFourth.Predicate8 x) (h15 : terminalEasyFourth.Predicate9 x) (h16 : terminalSmall.Predicate11 x) (h17 : terminalSmall.Predicate33 x) : False := by
  unfold flatWronskian.Predicate19 at h0
  unfold flatWronskianNative6412.Predicate18 at h1
  unfold terminalEasyFourth.AdaptiveCut at h2
  unfold terminalEasyFourth.Predicate0 at h3
  unfold terminalEasyFourth.Predicate1 at h4
  unfold terminalEasyFourth.Predicate10 at h5
  unfold terminalEasyFourth.Predicate11 at h6
  unfold terminalEasyFourth.Predicate12 at h7
  unfold terminalEasyFourth.Predicate13 at h8
  unfold terminalEasyFourth.Predicate14 at h9
  unfold terminalEasyFourth.Predicate15 at h10
  unfold terminalEasyFourth.Predicate16 at h11
  unfold terminalEasyFourth.Predicate3 at h12
  unfold terminalEasyFourth.Predicate4 at h13
  unfold terminalEasyFourth.Predicate8 at h14
  unfold terminalEasyFourth.Predicate9 at h15
  unfold terminalSmall.Predicate11 at h16
  unfold terminalSmall.Predicate33 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem close26 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate20 x) (h1 : flatWronskianNative6412.Predicate18 x) (h2 : terminalEasyFourth.AdaptiveCut x) (h3 : terminalEasyFourth.Predicate0 x) (h4 : terminalEasyFourth.Predicate1 x) (h5 : terminalEasyFourth.Predicate10 x) (h6 : terminalEasyFourth.Predicate11 x) (h7 : terminalEasyFourth.Predicate12 x) (h8 : terminalEasyFourth.Predicate13 x) (h9 : terminalEasyFourth.Predicate14 x) (h10 : terminalEasyFourth.Predicate15 x) (h11 : terminalEasyFourth.Predicate16 x) (h12 : terminalEasyFourth.Predicate3 x) (h13 : terminalEasyFourth.Predicate4 x) (h14 : terminalEasyFourth.Predicate8 x) (h15 : terminalEasyFourth.Predicate9 x) (h16 : terminalSmall.Predicate11 x) (h17 : terminalSmall.Predicate33 x) : False := by
  unfold flatWronskian.Predicate20 at h0
  unfold flatWronskianNative6412.Predicate18 at h1
  unfold terminalEasyFourth.AdaptiveCut at h2
  unfold terminalEasyFourth.Predicate0 at h3
  unfold terminalEasyFourth.Predicate1 at h4
  unfold terminalEasyFourth.Predicate10 at h5
  unfold terminalEasyFourth.Predicate11 at h6
  unfold terminalEasyFourth.Predicate12 at h7
  unfold terminalEasyFourth.Predicate13 at h8
  unfold terminalEasyFourth.Predicate14 at h9
  unfold terminalEasyFourth.Predicate15 at h10
  unfold terminalEasyFourth.Predicate16 at h11
  unfold terminalEasyFourth.Predicate3 at h12
  unfold terminalEasyFourth.Predicate4 at h13
  unfold terminalEasyFourth.Predicate8 at h14
  unfold terminalEasyFourth.Predicate9 at h15
  unfold terminalSmall.Predicate11 at h16
  unfold terminalSmall.Predicate33 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem close27 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate21 x) (h1 : flatWronskianNative6412.Predicate18 x) (h2 : terminalEasyFourth.AdaptiveCut x) (h3 : terminalEasyFourth.Predicate0 x) (h4 : terminalEasyFourth.Predicate1 x) (h5 : terminalEasyFourth.Predicate10 x) (h6 : terminalEasyFourth.Predicate11 x) (h7 : terminalEasyFourth.Predicate12 x) (h8 : terminalEasyFourth.Predicate13 x) (h9 : terminalEasyFourth.Predicate14 x) (h10 : terminalEasyFourth.Predicate15 x) (h11 : terminalEasyFourth.Predicate16 x) (h12 : terminalEasyFourth.Predicate17 x) (h13 : terminalEasyFourth.Predicate3 x) (h14 : terminalEasyFourth.Predicate4 x) (h15 : terminalEasyFourth.Predicate9 x) (h16 : terminalSmall.Predicate11 x) (h17 : terminalSmall.Predicate33 x) : False := by
  unfold flatWronskian.Predicate21 at h0
  unfold flatWronskianNative6412.Predicate18 at h1
  unfold terminalEasyFourth.AdaptiveCut at h2
  unfold terminalEasyFourth.Predicate0 at h3
  unfold terminalEasyFourth.Predicate1 at h4
  unfold terminalEasyFourth.Predicate10 at h5
  unfold terminalEasyFourth.Predicate11 at h6
  unfold terminalEasyFourth.Predicate12 at h7
  unfold terminalEasyFourth.Predicate13 at h8
  unfold terminalEasyFourth.Predicate14 at h9
  unfold terminalEasyFourth.Predicate15 at h10
  unfold terminalEasyFourth.Predicate16 at h11
  unfold terminalEasyFourth.Predicate17 at h12
  unfold terminalEasyFourth.Predicate3 at h13
  unfold terminalEasyFourth.Predicate4 at h14
  unfold terminalEasyFourth.Predicate9 at h15
  unfold terminalSmall.Predicate11 at h16
  unfold terminalSmall.Predicate33 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem close28 (x : ℕ→ℚ) (h0 : flatWronskian.Predicate22 x) (h1 : flatWronskianNative6412.Predicate18 x) (h2 : terminalEasyFourth.AdaptiveCut x) (h3 : terminalEasyFourth.Predicate1 x) (h4 : terminalEasyFourth.Predicate10 x) (h5 : terminalEasyFourth.Predicate11 x) (h6 : terminalEasyFourth.Predicate12 x) (h7 : terminalEasyFourth.Predicate13 x) (h8 : terminalEasyFourth.Predicate14 x) (h9 : terminalEasyFourth.Predicate15 x) (h10 : terminalEasyFourth.Predicate16 x) (h11 : terminalEasyFourth.Predicate3 x) (h12 : terminalEasyFourth.Predicate4 x) (h13 : terminalEasyFourth.Predicate5 x) (h14 : terminalEasyFourth.Predicate6 x) (h15 : terminalEasyFourth.Predicate8 x) (h16 : terminalEasyFourth.Predicate9 x) (h17 : terminalSmall.Predicate11 x) (h18 : terminalSmall.Predicate33 x) : False := by
  unfold flatWronskian.Predicate22 at h0
  unfold flatWronskianNative6412.Predicate18 at h1
  unfold terminalEasyFourth.AdaptiveCut at h2
  unfold terminalEasyFourth.Predicate1 at h3
  unfold terminalEasyFourth.Predicate10 at h4
  unfold terminalEasyFourth.Predicate11 at h5
  unfold terminalEasyFourth.Predicate12 at h6
  unfold terminalEasyFourth.Predicate13 at h7
  unfold terminalEasyFourth.Predicate14 at h8
  unfold terminalEasyFourth.Predicate15 at h9
  unfold terminalEasyFourth.Predicate16 at h10
  unfold terminalEasyFourth.Predicate3 at h11
  unfold terminalEasyFourth.Predicate4 at h12
  unfold terminalEasyFourth.Predicate5 at h13
  unfold terminalEasyFourth.Predicate6 at h14
  unfold terminalEasyFourth.Predicate8 at h15
  unfold terminalEasyFourth.Predicate9 at h16
  unfold terminalSmall.Predicate11 at h17
  unfold terminalSmall.Predicate33 at h18
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private theorem close29 (x : ℕ→ℚ) (h0 : Adaptive6419 x) (h1 : flatWronskianNative6412.Predicate19 x) (h2 : terminalEasyFourth.AdaptiveCut x) (h3 : terminalEasyFourth.Predicate0 x) (h4 : terminalEasyFourth.Predicate1 x) (h5 : terminalEasyFourth.Predicate10 x) (h6 : terminalEasyFourth.Predicate11 x) (h7 : terminalEasyFourth.Predicate12 x) (h8 : terminalEasyFourth.Predicate13 x) (h9 : terminalEasyFourth.Predicate14 x) (h10 : terminalEasyFourth.Predicate15 x) (h11 : terminalEasyFourth.Predicate16 x) (h12 : terminalEasyFourth.Predicate2 x) (h13 : terminalEasyFourth.Predicate4 x) (h14 : terminalEasyFourth.Predicate8 x) (h15 : terminalEasyFourth.Predicate9 x) (h16 : terminalSmall.Predicate11 x) (h17 : terminalSmall.Predicate33 x) : False := by
  unfold Adaptive6419 at h0
  unfold flatWronskianNative6412.Predicate19 at h1
  unfold terminalEasyFourth.AdaptiveCut at h2
  unfold terminalEasyFourth.Predicate0 at h3
  unfold terminalEasyFourth.Predicate1 at h4
  unfold terminalEasyFourth.Predicate10 at h5
  unfold terminalEasyFourth.Predicate11 at h6
  unfold terminalEasyFourth.Predicate12 at h7
  unfold terminalEasyFourth.Predicate13 at h8
  unfold terminalEasyFourth.Predicate14 at h9
  unfold terminalEasyFourth.Predicate15 at h10
  unfold terminalEasyFourth.Predicate16 at h11
  unfold terminalEasyFourth.Predicate2 at h12
  unfold terminalEasyFourth.Predicate4 at h13
  unfold terminalEasyFourth.Predicate8 at h14
  unfold terminalEasyFourth.Predicate9 at h15
  unfold terminalSmall.Predicate11 at h16
  unfold terminalSmall.Predicate33 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem close30 (x : ℕ→ℚ) (h0 : Adaptive6419 x) (h1 : flatWronskianNative6412.Predicate20 x) (h2 : terminalEasyFourth.AdaptiveCut x) (h3 : terminalEasyFourth.Predicate0 x) (h4 : terminalEasyFourth.Predicate1 x) (h5 : terminalEasyFourth.Predicate10 x) (h6 : terminalEasyFourth.Predicate11 x) (h7 : terminalEasyFourth.Predicate12 x) (h8 : terminalEasyFourth.Predicate13 x) (h9 : terminalEasyFourth.Predicate14 x) (h10 : terminalEasyFourth.Predicate16 x) (h11 : terminalEasyFourth.Predicate2 x) (h12 : terminalEasyFourth.Predicate4 x) (h13 : terminalEasyFourth.Predicate7 x) (h14 : terminalEasyFourth.Predicate8 x) (h15 : terminalEasyFourth.Predicate9 x) (h16 : terminalSmall.Predicate11 x) (h17 : terminalSmall.Predicate33 x) : False := by
  unfold Adaptive6419 at h0
  unfold flatWronskianNative6412.Predicate20 at h1
  unfold terminalEasyFourth.AdaptiveCut at h2
  unfold terminalEasyFourth.Predicate0 at h3
  unfold terminalEasyFourth.Predicate1 at h4
  unfold terminalEasyFourth.Predicate10 at h5
  unfold terminalEasyFourth.Predicate11 at h6
  unfold terminalEasyFourth.Predicate12 at h7
  unfold terminalEasyFourth.Predicate13 at h8
  unfold terminalEasyFourth.Predicate14 at h9
  unfold terminalEasyFourth.Predicate16 at h10
  unfold terminalEasyFourth.Predicate2 at h11
  unfold terminalEasyFourth.Predicate4 at h12
  unfold terminalEasyFourth.Predicate7 at h13
  unfold terminalEasyFourth.Predicate8 at h14
  unfold terminalEasyFourth.Predicate9 at h15
  unfold terminalSmall.Predicate11 at h16
  unfold terminalSmall.Predicate33 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem close31 (x : ℕ→ℚ) (h0 : Adaptive6419 x) (h1 : flatWronskianNative6412.Predicate21 x) (h2 : terminalEasyFourth.AdaptiveCut x) (h3 : terminalEasyFourth.Predicate0 x) (h4 : terminalEasyFourth.Predicate1 x) (h5 : terminalEasyFourth.Predicate10 x) (h6 : terminalEasyFourth.Predicate11 x) (h7 : terminalEasyFourth.Predicate12 x) (h8 : terminalEasyFourth.Predicate13 x) (h9 : terminalEasyFourth.Predicate14 x) (h10 : terminalEasyFourth.Predicate15 x) (h11 : terminalEasyFourth.Predicate16 x) (h12 : terminalEasyFourth.Predicate2 x) (h13 : terminalEasyFourth.Predicate4 x) (h14 : terminalEasyFourth.Predicate8 x) (h15 : terminalEasyFourth.Predicate9 x) (h16 : terminalSmall.Predicate11 x) (h17 : terminalSmall.Predicate33 x) : False := by
  unfold Adaptive6419 at h0
  unfold flatWronskianNative6412.Predicate21 at h1
  unfold terminalEasyFourth.AdaptiveCut at h2
  unfold terminalEasyFourth.Predicate0 at h3
  unfold terminalEasyFourth.Predicate1 at h4
  unfold terminalEasyFourth.Predicate10 at h5
  unfold terminalEasyFourth.Predicate11 at h6
  unfold terminalEasyFourth.Predicate12 at h7
  unfold terminalEasyFourth.Predicate13 at h8
  unfold terminalEasyFourth.Predicate14 at h9
  unfold terminalEasyFourth.Predicate15 at h10
  unfold terminalEasyFourth.Predicate16 at h11
  unfold terminalEasyFourth.Predicate2 at h12
  unfold terminalEasyFourth.Predicate4 at h13
  unfold terminalEasyFourth.Predicate8 at h14
  unfold terminalEasyFourth.Predicate9 at h15
  unfold terminalSmall.Predicate11 at h16
  unfold terminalSmall.Predicate33 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem close32 (x : ℕ→ℚ) (h0 : Adaptive6419 x) (h1 : flatWronskianNative6412.Predicate22 x) (h2 : terminalEasyFourth.AdaptiveCut x) (h3 : terminalEasyFourth.Predicate0 x) (h4 : terminalEasyFourth.Predicate1 x) (h5 : terminalEasyFourth.Predicate10 x) (h6 : terminalEasyFourth.Predicate11 x) (h7 : terminalEasyFourth.Predicate12 x) (h8 : terminalEasyFourth.Predicate13 x) (h9 : terminalEasyFourth.Predicate14 x) (h10 : terminalEasyFourth.Predicate16 x) (h11 : terminalEasyFourth.Predicate2 x) (h12 : terminalEasyFourth.Predicate4 x) (h13 : terminalEasyFourth.Predicate7 x) (h14 : terminalEasyFourth.Predicate8 x) (h15 : terminalEasyFourth.Predicate9 x) (h16 : terminalSmall.Predicate11 x) (h17 : terminalSmall.Predicate33 x) : False := by
  unfold Adaptive6419 at h0
  unfold flatWronskianNative6412.Predicate22 at h1
  unfold terminalEasyFourth.AdaptiveCut at h2
  unfold terminalEasyFourth.Predicate0 at h3
  unfold terminalEasyFourth.Predicate1 at h4
  unfold terminalEasyFourth.Predicate10 at h5
  unfold terminalEasyFourth.Predicate11 at h6
  unfold terminalEasyFourth.Predicate12 at h7
  unfold terminalEasyFourth.Predicate13 at h8
  unfold terminalEasyFourth.Predicate14 at h9
  unfold terminalEasyFourth.Predicate16 at h10
  unfold terminalEasyFourth.Predicate2 at h11
  unfold terminalEasyFourth.Predicate4 at h12
  unfold terminalEasyFourth.Predicate7 at h13
  unfold terminalEasyFourth.Predicate8 at h14
  unfold terminalEasyFourth.Predicate9 at h15
  unfold terminalSmall.Predicate11 at h16
  unfold terminalSmall.Predicate33 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem close33 (x : ℕ→ℚ) (h0 : Aux107 x) (h1 : flatWronskianJoint6412.Predicate13 x) (h2 : terminalEasyFourth.Predicate1 x) (h3 : terminalEasyFourth.Predicate3 x) (h4 : terminalEasyFourth.Predicate4 x) (h5 : terminalEasyFourth.Predicate5 x) (h6 : terminalEasyFourth.Predicate6 x) : False := by
  unfold Aux107 at h0
  unfold flatWronskianJoint6412.Predicate13 at h1
  unfold terminalEasyFourth.Predicate1 at h2
  unfold terminalEasyFourth.Predicate3 at h3
  unfold terminalEasyFourth.Predicate4 at h4
  unfold terminalEasyFourth.Predicate5 at h5
  unfold terminalEasyFourth.Predicate6 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]
private theorem close34 (x : ℕ→ℚ) (h0 : Aux107 x) (h1 : flatWronskianJoint6412.Predicate18 x) (h2 : terminalEasyFourth.Predicate1 x) (h3 : terminalEasyFourth.Predicate3 x) (h4 : terminalEasyFourth.Predicate4 x) (h5 : terminalEasyFourth.Predicate5 x) (h6 : terminalEasyFourth.Predicate6 x) : False := by
  unfold Aux107 at h0
  unfold flatWronskianJoint6412.Predicate18 at h1
  unfold terminalEasyFourth.Predicate1 at h2
  unfold terminalEasyFourth.Predicate3 at h3
  unfold terminalEasyFourth.Predicate4 at h4
  unfold terminalEasyFourth.Predicate5 at h5
  unfold terminalEasyFourth.Predicate6 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]
private theorem close35 (x : ℕ→ℚ) (h0 : Adaptive6419 x) (h1 : flatWronskianJoint6412.Predicate19 x) (h2 : terminalEasyFourth.AdaptiveCut x) (h3 : terminalEasyFourth.Predicate0 x) (h4 : terminalEasyFourth.Predicate1 x) (h5 : terminalEasyFourth.Predicate11 x) (h6 : terminalEasyFourth.Predicate12 x) (h7 : terminalEasyFourth.Predicate13 x) (h8 : terminalEasyFourth.Predicate14 x) (h9 : terminalEasyFourth.Predicate16 x) (h10 : terminalEasyFourth.Predicate2 x) (h11 : terminalEasyFourth.Predicate4 x) (h12 : terminalEasyFourth.Predicate7 x) (h13 : terminalEasyFourth.Predicate8 x) (h14 : terminalEasyFourth.Predicate9 x) (h15 : terminalSmall.Predicate11 x) (h16 : terminalSmall.Predicate32 x) : False := by
  unfold Adaptive6419 at h0
  unfold flatWronskianJoint6412.Predicate19 at h1
  unfold terminalEasyFourth.AdaptiveCut at h2
  unfold terminalEasyFourth.Predicate0 at h3
  unfold terminalEasyFourth.Predicate1 at h4
  unfold terminalEasyFourth.Predicate11 at h5
  unfold terminalEasyFourth.Predicate12 at h6
  unfold terminalEasyFourth.Predicate13 at h7
  unfold terminalEasyFourth.Predicate14 at h8
  unfold terminalEasyFourth.Predicate16 at h9
  unfold terminalEasyFourth.Predicate2 at h10
  unfold terminalEasyFourth.Predicate4 at h11
  unfold terminalEasyFourth.Predicate7 at h12
  unfold terminalEasyFourth.Predicate8 at h13
  unfold terminalEasyFourth.Predicate9 at h14
  unfold terminalSmall.Predicate11 at h15
  unfold terminalSmall.Predicate32 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem close36 (x : ℕ→ℚ) (h0 : Adaptive6419 x) (h1 : flatWronskianJoint6412.Predicate20 x) (h2 : terminalEasyFourth.AdaptiveCut x) (h3 : terminalEasyFourth.Predicate0 x) (h4 : terminalEasyFourth.Predicate1 x) (h5 : terminalEasyFourth.Predicate11 x) (h6 : terminalEasyFourth.Predicate12 x) (h7 : terminalEasyFourth.Predicate13 x) (h8 : terminalEasyFourth.Predicate14 x) (h9 : terminalEasyFourth.Predicate16 x) (h10 : terminalEasyFourth.Predicate2 x) (h11 : terminalEasyFourth.Predicate4 x) (h12 : terminalEasyFourth.Predicate7 x) (h13 : terminalEasyFourth.Predicate8 x) (h14 : terminalEasyFourth.Predicate9 x) (h15 : terminalSmall.Predicate11 x) (h16 : terminalSmall.Predicate32 x) : False := by
  unfold Adaptive6419 at h0
  unfold flatWronskianJoint6412.Predicate20 at h1
  unfold terminalEasyFourth.AdaptiveCut at h2
  unfold terminalEasyFourth.Predicate0 at h3
  unfold terminalEasyFourth.Predicate1 at h4
  unfold terminalEasyFourth.Predicate11 at h5
  unfold terminalEasyFourth.Predicate12 at h6
  unfold terminalEasyFourth.Predicate13 at h7
  unfold terminalEasyFourth.Predicate14 at h8
  unfold terminalEasyFourth.Predicate16 at h9
  unfold terminalEasyFourth.Predicate2 at h10
  unfold terminalEasyFourth.Predicate4 at h11
  unfold terminalEasyFourth.Predicate7 at h12
  unfold terminalEasyFourth.Predicate8 at h13
  unfold terminalEasyFourth.Predicate9 at h14
  unfold terminalSmall.Predicate11 at h15
  unfold terminalSmall.Predicate32 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem close37 (x : ℕ→ℚ) (h0 : Adaptive6419 x) (h1 : flatWronskianJoint6412.Predicate21 x) (h2 : terminalEasyFourth.AdaptiveCut x) (h3 : terminalEasyFourth.Predicate0 x) (h4 : terminalEasyFourth.Predicate1 x) (h5 : terminalEasyFourth.Predicate11 x) (h6 : terminalEasyFourth.Predicate12 x) (h7 : terminalEasyFourth.Predicate13 x) (h8 : terminalEasyFourth.Predicate14 x) (h9 : terminalEasyFourth.Predicate16 x) (h10 : terminalEasyFourth.Predicate2 x) (h11 : terminalEasyFourth.Predicate4 x) (h12 : terminalEasyFourth.Predicate7 x) (h13 : terminalEasyFourth.Predicate8 x) (h14 : terminalEasyFourth.Predicate9 x) (h15 : terminalSmall.Predicate11 x) (h16 : terminalSmall.Predicate32 x) : False := by
  unfold Adaptive6419 at h0
  unfold flatWronskianJoint6412.Predicate21 at h1
  unfold terminalEasyFourth.AdaptiveCut at h2
  unfold terminalEasyFourth.Predicate0 at h3
  unfold terminalEasyFourth.Predicate1 at h4
  unfold terminalEasyFourth.Predicate11 at h5
  unfold terminalEasyFourth.Predicate12 at h6
  unfold terminalEasyFourth.Predicate13 at h7
  unfold terminalEasyFourth.Predicate14 at h8
  unfold terminalEasyFourth.Predicate16 at h9
  unfold terminalEasyFourth.Predicate2 at h10
  unfold terminalEasyFourth.Predicate4 at h11
  unfold terminalEasyFourth.Predicate7 at h12
  unfold terminalEasyFourth.Predicate8 at h13
  unfold terminalEasyFourth.Predicate9 at h14
  unfold terminalSmall.Predicate11 at h15
  unfold terminalSmall.Predicate32 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem close38 (x : ℕ→ℚ) (h0 : Adaptive6419 x) (h1 : flatWronskianJoint6412.Predicate22 x) (h2 : terminalEasyFourth.AdaptiveCut x) (h3 : terminalEasyFourth.Predicate0 x) (h4 : terminalEasyFourth.Predicate1 x) (h5 : terminalEasyFourth.Predicate11 x) (h6 : terminalEasyFourth.Predicate12 x) (h7 : terminalEasyFourth.Predicate13 x) (h8 : terminalEasyFourth.Predicate14 x) (h9 : terminalEasyFourth.Predicate16 x) (h10 : terminalEasyFourth.Predicate2 x) (h11 : terminalEasyFourth.Predicate4 x) (h12 : terminalEasyFourth.Predicate7 x) (h13 : terminalEasyFourth.Predicate8 x) (h14 : terminalEasyFourth.Predicate9 x) (h15 : terminalSmall.Predicate11 x) (h16 : terminalSmall.Predicate32 x) : False := by
  unfold Adaptive6419 at h0
  unfold flatWronskianJoint6412.Predicate22 at h1
  unfold terminalEasyFourth.AdaptiveCut at h2
  unfold terminalEasyFourth.Predicate0 at h3
  unfold terminalEasyFourth.Predicate1 at h4
  unfold terminalEasyFourth.Predicate11 at h5
  unfold terminalEasyFourth.Predicate12 at h6
  unfold terminalEasyFourth.Predicate13 at h7
  unfold terminalEasyFourth.Predicate14 at h8
  unfold terminalEasyFourth.Predicate16 at h9
  unfold terminalEasyFourth.Predicate2 at h10
  unfold terminalEasyFourth.Predicate4 at h11
  unfold terminalEasyFourth.Predicate7 at h12
  unfold terminalEasyFourth.Predicate8 at h13
  unfold terminalEasyFourth.Predicate9 at h14
  unfold terminalSmall.Predicate11 at h15
  unfold terminalSmall.Predicate32 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem close39 (x : ℕ→ℚ) (h0 : Adaptive6419 x) (h1 : flatWronskianJoint6412.Predicate19 x) (h2 : terminalEasyFourth.AdaptiveCut x) (h3 : terminalEasyFourth.Predicate0 x) (h4 : terminalEasyFourth.Predicate1 x) (h5 : terminalEasyFourth.Predicate10 x) (h6 : terminalEasyFourth.Predicate11 x) (h7 : terminalEasyFourth.Predicate12 x) (h8 : terminalEasyFourth.Predicate13 x) (h9 : terminalEasyFourth.Predicate14 x) (h10 : terminalEasyFourth.Predicate16 x) (h11 : terminalEasyFourth.Predicate2 x) (h12 : terminalEasyFourth.Predicate4 x) (h13 : terminalEasyFourth.Predicate7 x) (h14 : terminalEasyFourth.Predicate8 x) (h15 : terminalEasyFourth.Predicate9 x) (h16 : terminalSmall.Predicate11 x) (h17 : terminalSmall.Predicate33 x) : False := by
  unfold Adaptive6419 at h0
  unfold flatWronskianJoint6412.Predicate19 at h1
  unfold terminalEasyFourth.AdaptiveCut at h2
  unfold terminalEasyFourth.Predicate0 at h3
  unfold terminalEasyFourth.Predicate1 at h4
  unfold terminalEasyFourth.Predicate10 at h5
  unfold terminalEasyFourth.Predicate11 at h6
  unfold terminalEasyFourth.Predicate12 at h7
  unfold terminalEasyFourth.Predicate13 at h8
  unfold terminalEasyFourth.Predicate14 at h9
  unfold terminalEasyFourth.Predicate16 at h10
  unfold terminalEasyFourth.Predicate2 at h11
  unfold terminalEasyFourth.Predicate4 at h12
  unfold terminalEasyFourth.Predicate7 at h13
  unfold terminalEasyFourth.Predicate8 at h14
  unfold terminalEasyFourth.Predicate9 at h15
  unfold terminalSmall.Predicate11 at h16
  unfold terminalSmall.Predicate33 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem close40 (x : ℕ→ℚ) (h0 : Adaptive6419 x) (h1 : flatWronskianJoint6412.Predicate20 x) (h2 : terminalEasyFourth.AdaptiveCut x) (h3 : terminalEasyFourth.Predicate0 x) (h4 : terminalEasyFourth.Predicate1 x) (h5 : terminalEasyFourth.Predicate10 x) (h6 : terminalEasyFourth.Predicate11 x) (h7 : terminalEasyFourth.Predicate12 x) (h8 : terminalEasyFourth.Predicate13 x) (h9 : terminalEasyFourth.Predicate14 x) (h10 : terminalEasyFourth.Predicate15 x) (h11 : terminalEasyFourth.Predicate16 x) (h12 : terminalEasyFourth.Predicate2 x) (h13 : terminalEasyFourth.Predicate4 x) (h14 : terminalEasyFourth.Predicate8 x) (h15 : terminalEasyFourth.Predicate9 x) (h16 : terminalSmall.Predicate11 x) (h17 : terminalSmall.Predicate33 x) : False := by
  unfold Adaptive6419 at h0
  unfold flatWronskianJoint6412.Predicate20 at h1
  unfold terminalEasyFourth.AdaptiveCut at h2
  unfold terminalEasyFourth.Predicate0 at h3
  unfold terminalEasyFourth.Predicate1 at h4
  unfold terminalEasyFourth.Predicate10 at h5
  unfold terminalEasyFourth.Predicate11 at h6
  unfold terminalEasyFourth.Predicate12 at h7
  unfold terminalEasyFourth.Predicate13 at h8
  unfold terminalEasyFourth.Predicate14 at h9
  unfold terminalEasyFourth.Predicate15 at h10
  unfold terminalEasyFourth.Predicate16 at h11
  unfold terminalEasyFourth.Predicate2 at h12
  unfold terminalEasyFourth.Predicate4 at h13
  unfold terminalEasyFourth.Predicate8 at h14
  unfold terminalEasyFourth.Predicate9 at h15
  unfold terminalSmall.Predicate11 at h16
  unfold terminalSmall.Predicate33 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem close41 (x : ℕ→ℚ) (h0 : Adaptive6419 x) (h1 : flatWronskianJoint6412.Predicate21 x) (h2 : terminalEasyFourth.AdaptiveCut x) (h3 : terminalEasyFourth.Predicate0 x) (h4 : terminalEasyFourth.Predicate1 x) (h5 : terminalEasyFourth.Predicate10 x) (h6 : terminalEasyFourth.Predicate11 x) (h7 : terminalEasyFourth.Predicate12 x) (h8 : terminalEasyFourth.Predicate13 x) (h9 : terminalEasyFourth.Predicate14 x) (h10 : terminalEasyFourth.Predicate15 x) (h11 : terminalEasyFourth.Predicate16 x) (h12 : terminalEasyFourth.Predicate2 x) (h13 : terminalEasyFourth.Predicate4 x) (h14 : terminalEasyFourth.Predicate8 x) (h15 : terminalEasyFourth.Predicate9 x) (h16 : terminalSmall.Predicate11 x) (h17 : terminalSmall.Predicate33 x) : False := by
  unfold Adaptive6419 at h0
  unfold flatWronskianJoint6412.Predicate21 at h1
  unfold terminalEasyFourth.AdaptiveCut at h2
  unfold terminalEasyFourth.Predicate0 at h3
  unfold terminalEasyFourth.Predicate1 at h4
  unfold terminalEasyFourth.Predicate10 at h5
  unfold terminalEasyFourth.Predicate11 at h6
  unfold terminalEasyFourth.Predicate12 at h7
  unfold terminalEasyFourth.Predicate13 at h8
  unfold terminalEasyFourth.Predicate14 at h9
  unfold terminalEasyFourth.Predicate15 at h10
  unfold terminalEasyFourth.Predicate16 at h11
  unfold terminalEasyFourth.Predicate2 at h12
  unfold terminalEasyFourth.Predicate4 at h13
  unfold terminalEasyFourth.Predicate8 at h14
  unfold terminalEasyFourth.Predicate9 at h15
  unfold terminalSmall.Predicate11 at h16
  unfold terminalSmall.Predicate33 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem close42 (x : ℕ→ℚ) (h0 : Adaptive6419 x) (h1 : flatWronskianJoint6412.Predicate22 x) (h2 : terminalEasyFourth.AdaptiveCut x) (h3 : terminalEasyFourth.Predicate0 x) (h4 : terminalEasyFourth.Predicate1 x) (h5 : terminalEasyFourth.Predicate10 x) (h6 : terminalEasyFourth.Predicate11 x) (h7 : terminalEasyFourth.Predicate12 x) (h8 : terminalEasyFourth.Predicate13 x) (h9 : terminalEasyFourth.Predicate14 x) (h10 : terminalEasyFourth.Predicate15 x) (h11 : terminalEasyFourth.Predicate16 x) (h12 : terminalEasyFourth.Predicate2 x) (h13 : terminalEasyFourth.Predicate4 x) (h14 : terminalEasyFourth.Predicate8 x) (h15 : terminalEasyFourth.Predicate9 x) (h16 : terminalSmall.Predicate11 x) (h17 : terminalSmall.Predicate33 x) : False := by
  unfold Adaptive6419 at h0
  unfold flatWronskianJoint6412.Predicate22 at h1
  unfold terminalEasyFourth.AdaptiveCut at h2
  unfold terminalEasyFourth.Predicate0 at h3
  unfold terminalEasyFourth.Predicate1 at h4
  unfold terminalEasyFourth.Predicate10 at h5
  unfold terminalEasyFourth.Predicate11 at h6
  unfold terminalEasyFourth.Predicate12 at h7
  unfold terminalEasyFourth.Predicate13 at h8
  unfold terminalEasyFourth.Predicate14 at h9
  unfold terminalEasyFourth.Predicate15 at h10
  unfold terminalEasyFourth.Predicate16 at h11
  unfold terminalEasyFourth.Predicate2 at h12
  unfold terminalEasyFourth.Predicate4 at h13
  unfold terminalEasyFourth.Predicate8 at h14
  unfold terminalEasyFourth.Predicate9 at h15
  unfold terminalSmall.Predicate11 at h16
  unfold terminalSmall.Predicate33 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
theorem exclude (x : ℕ→ℚ) (rows : TerminalComparisonRows x) (src : terminalEasyFourth.NativeRows x)
    (cut : terminalEasyFourth.AdaptiveCut x) (physical : Adaptive6419 x) : False := by
  rcases rows.scope with ⟨a100,a101,a106,np,flatp⟩|⟨a102,a105,a109,a107,jp⟩
  · rcases rows.shifted with branch0 | branch0
    · rcases rows.price with branch1 | branch1 | branch1 | branch1 | branch1 | branch1
      · exact close0 x a100 branch1 src.row1 src.row3 src.row5 src.row6
      · exact close1 x a100 branch1 src.row1 src.row3 src.row4 src.row5 src.row6
      · rcases np with branch2 | branch2 | branch2 | branch2 | branch2 | branch2
        · exact close2 x branch1 branch2 cut src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row16 src.row3 src.row4 src.row7 src.row8 src.row9 rows.base11 branch0
        · exact close3 x branch1 branch2 cut src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row16 src.row3 src.row4 src.row7 src.row8 src.row9 rows.base11 branch0
        · exact close4 x physical branch2 cut src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row16 src.row2 src.row4 src.row7 src.row8 src.row9 rows.base11 branch0
        · exact close5 x physical branch2 cut src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row16 src.row2 src.row4 src.row8 src.row9 branch0
        · exact close6 x physical branch2 cut src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row16 src.row2 src.row4 src.row8 src.row9 branch0
        · exact close7 x physical branch2 cut src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row16 src.row2 src.row4 src.row8 src.row9 branch0
      · rcases np with branch2 | branch2 | branch2 | branch2 | branch2 | branch2
        · exact close8 x branch1 branch2 cut src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row16 src.row3 src.row4 src.row7 src.row8 src.row9 rows.base11 branch0
        · exact close9 x branch1 branch2 cut src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row16 src.row3 src.row4 src.row7 src.row8 src.row9 rows.base11 branch0
        · exact close4 x physical branch2 cut src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row16 src.row2 src.row4 src.row7 src.row8 src.row9 rows.base11 branch0
        · exact close5 x physical branch2 cut src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row16 src.row2 src.row4 src.row8 src.row9 branch0
        · exact close6 x physical branch2 cut src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row16 src.row2 src.row4 src.row8 src.row9 branch0
        · exact close7 x physical branch2 cut src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row16 src.row2 src.row4 src.row8 src.row9 branch0
      · rcases np with branch2 | branch2 | branch2 | branch2 | branch2 | branch2
        · exact close10 x branch1 branch2 cut src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row16 src.row3 src.row4 src.row8 src.row9 branch0
        · exact close11 x branch1 branch2 cut src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row16 src.row3 src.row4 src.row8 src.row9 branch0
        · exact close12 x physical branch2 cut src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row16 src.row2 src.row4 src.row8 src.row9 branch0
        · exact close13 x physical branch2 cut src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row16 src.row2 src.row4 src.row7 src.row8 src.row9 rows.base11 branch0
        · exact close6 x physical branch2 cut src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row16 src.row2 src.row4 src.row8 src.row9 branch0
        · exact close7 x physical branch2 cut src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row16 src.row2 src.row4 src.row8 src.row9 branch0
      · rcases np with branch2 | branch2 | branch2 | branch2 | branch2 | branch2
        · exact close14 x branch1 branch2 cut src.row1 src.row11 src.row12 src.row13 src.row14 src.row16 src.row3 src.row4 src.row5 src.row6 src.row7 src.row8 src.row9 rows.base11 branch0
        · exact close15 x branch1 branch2 cut src.row1 src.row11 src.row12 src.row14 src.row16 src.row17 src.row3 src.row4 src.row5 src.row6 src.row7 rows.base11 branch0
        · exact close4 x physical branch2 cut src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row16 src.row2 src.row4 src.row7 src.row8 src.row9 rows.base11 branch0
        · exact close13 x physical branch2 cut src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row16 src.row2 src.row4 src.row7 src.row8 src.row9 rows.base11 branch0
        · exact close16 x physical branch2 cut src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row16 src.row2 src.row4 src.row7 src.row8 src.row9 rows.base11 branch0
        · exact close17 x physical branch2 cut src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row16 src.row2 src.row4 src.row7 src.row8 src.row9 rows.base11 branch0
    · rcases np with branch1 | branch1 | branch1 | branch1 | branch1 | branch1
      · rcases rows.price6410 with branch2 | branch2 | branch2 | branch2 | branch2 | branch2
        · exact close18 x physical cut src.row1 src.row12 src.row13 src.row15 src.row16 src.row27 src.row3 src.row5 src.row6 src.row8 src.row9 branch2
        · exact close19 x a100 src.row1 src.row3 src.row4 src.row5 src.row6 branch2
        · exact close20 x branch1 cut src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row16 src.row3 src.row4 src.row5 src.row6 src.row7 src.row8 src.row9 rows.base11 branch2 branch0
        · exact close21 x branch1 cut src.row0 src.row1 src.row10 src.row11 src.row12 src.row14 src.row16 src.row17 src.row3 src.row4 src.row7 rows.base11 branch2 branch0
        · exact close22 x branch1 cut src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row16 src.row3 src.row4 src.row8 src.row9 rows.base11 branch2 branch0
        · exact close23 x branch1 cut src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row16 src.row3 src.row4 src.row8 src.row9 rows.base11 branch2 branch0
      · rcases rows.price with branch2 | branch2 | branch2 | branch2 | branch2 | branch2
        · exact close0 x a100 branch2 src.row1 src.row3 src.row5 src.row6
        · exact close24 x a100 a101 branch2 src.row1 src.row3 src.row5 src.row6
        · exact close25 x branch2 branch1 cut src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row16 src.row3 src.row4 src.row8 src.row9 rows.base11 branch0
        · exact close26 x branch2 branch1 cut src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row16 src.row3 src.row4 src.row8 src.row9 rows.base11 branch0
        · exact close27 x branch2 branch1 cut src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row16 src.row17 src.row3 src.row4 src.row9 rows.base11 branch0
        · exact close28 x branch2 branch1 cut src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row16 src.row3 src.row4 src.row5 src.row6 src.row8 src.row9 rows.base11 branch0
      · exact close29 x physical branch1 cut src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row16 src.row2 src.row4 src.row8 src.row9 rows.base11 branch0
      · exact close30 x physical branch1 cut src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row16 src.row2 src.row4 src.row7 src.row8 src.row9 rows.base11 branch0
      · exact close31 x physical branch1 cut src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row16 src.row2 src.row4 src.row8 src.row9 rows.base11 branch0
      · exact close32 x physical branch1 cut src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row16 src.row2 src.row4 src.row7 src.row8 src.row9 rows.base11 branch0
  · rcases rows.shifted with branch0 | branch0
    · rcases jp with branch1 | branch1 | branch1 | branch1 | branch1 | branch1
      · exact close33 x a107 branch1 src.row1 src.row3 src.row4 src.row5 src.row6
      · exact close34 x a107 branch1 src.row1 src.row3 src.row4 src.row5 src.row6
      · exact close35 x physical branch1 cut src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row16 src.row2 src.row4 src.row7 src.row8 src.row9 rows.base11 branch0
      · exact close36 x physical branch1 cut src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row16 src.row2 src.row4 src.row7 src.row8 src.row9 rows.base11 branch0
      · exact close37 x physical branch1 cut src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row16 src.row2 src.row4 src.row7 src.row8 src.row9 rows.base11 branch0
      · exact close38 x physical branch1 cut src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row16 src.row2 src.row4 src.row7 src.row8 src.row9 rows.base11 branch0
    · rcases jp with branch1 | branch1 | branch1 | branch1 | branch1 | branch1
      · exact close33 x a107 branch1 src.row1 src.row3 src.row4 src.row5 src.row6
      · exact close34 x a107 branch1 src.row1 src.row3 src.row4 src.row5 src.row6
      · exact close39 x physical branch1 cut src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row16 src.row2 src.row4 src.row7 src.row8 src.row9 rows.base11 branch0
      · exact close40 x physical branch1 cut src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row16 src.row2 src.row4 src.row8 src.row9 rows.base11 branch0
      · exact close41 x physical branch1 cut src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row16 src.row2 src.row4 src.row8 src.row9 rows.base11 branch0
      · exact close42 x physical branch1 cut src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row16 src.row2 src.row4 src.row8 src.row9 rows.base11 branch0
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.easyFourthCuts6412
