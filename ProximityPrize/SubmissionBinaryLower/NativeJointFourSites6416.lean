import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointTransport6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalTransportBonuses6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false

/-- Site bonuses at exponent four. -/
def TerminalSiteKind.lossIBonusFour6416 : TerminalSiteKind → ℤ
  | .three => -1
  | .one => 6
  | .zero => 6
  | _ => 0

private theorem hep_of (n : TerminalPointNumbers) :
    2 * n.halfPole - n.effectivePole = 0 ∨ 2 * n.halfPole - n.effectivePole = 1 := by
  dsimp only [TerminalPointNumbers.halfPole]; omega

private theorem hcr_of {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) :
    (n.crossPolynomial = n.firstNumerator + n.secondDenominator ∧
      n.firstNumerator + n.secondDenominator ≤ n.secondNumerator + n.firstDenominator) ∨
    (n.crossPolynomial = n.secondNumerator + n.firstDenominator ∧
      n.secondNumerator + n.firstDenominator ≤ n.firstNumerator + n.secondDenominator) ∨
    (n.firstNumerator + n.secondDenominator = n.secondNumerator + n.firstDenominator ∧
      n.firstNumerator + n.secondDenominator ≤ n.crossPolynomial) := by
  have h1 := data.cross_low
  have h2 := data.cross_upper_first
  have h3 := data.cross_upper_second
  omega

private theorem hsc_of {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) :
    (2 * n.effectivePole ≤ n.wronskianOrder ∧ n.shiftedLoss ≤ 2 * k.lowAllowance) ∨
    (n.wronskianOrder ≤ 2 * n.effectivePole ∧
      n.shiftedLoss ≤ 2 * n.effectivePole - n.wronskianOrder + 2 * k.lowAllowance) := by
  have h := data.shift_cap
  rcases le_total (2 * n.effectivePole) n.wronskianOrder with hle | hle
  · left; exact ⟨hle, by rw [max_eq_left (by omega)] at h; omega⟩
  · right; exact ⟨hle, by rw [max_eq_right (by omega)] at h; omega⟩

private theorem hpe_of {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) :
    (n.halfPole ≤ n.wronskianOrder - n.effectivePole ∧
      n.halfPole - k.lowAllowance ≤ n.leading + 2 * n.firstDirection) ∨
    n.wronskianOrder - n.effectivePole - k.lowAllowance - n.leading = 2 * n.firstDirection := by
  by_cases h : n.halfPole > n.wronskianOrder - n.effectivePole
  · exact Or.inr (data.polar_exact h)
  · left
    have hle : n.halfPole ≤ n.wronskianOrder - n.effectivePole := le_of_not_gt h
    have hp := data.polar_lower
    rw [min_eq_left hle] at hp
    exact ⟨hle, hp⟩

private theorem hpb_of {k : TerminalSiteKind} {n : TerminalPointNumbers} :
    let rem := n.wronskianOrder - n.halfPole - n.middle - k.lowAllowance
    (rem ≤ 0 ∧ n.middlePayment k.lowAllowance = 0) ∨
    (0 ≤ rem ∧ 2 * n.middlePayment k.lowAllowance - rem = 0) ∨
    (0 ≤ rem ∧ 2 * n.middlePayment k.lowAllowance - rem = 1) := by
  dsimp only [TerminalPointNumbers.middlePayment]
  set rem := n.wronskianOrder - n.halfPole - n.middle - k.lowAllowance
  rcases le_total rem 0 with hle | hle
  · left; exact ⟨hle, by rw [max_eq_left hle]; decide⟩
  · right
    rw [max_eq_right hle]
    omega

private theorem transportLeaf0 {o g g1 zd P wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ zd) (u6 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u7 : 2 * ep ≤ k) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf1 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : P = e2 + 2 * wp) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : o = 2 * e2 + zz) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf2 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ h) (u4 : 0 ≤ zd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf3 {o g1 P wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : o = 2 * e2 + zz) (u12 : x = e2 + wp) (u13 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf4 {o g1 P wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ o) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : P = e2 + 2 * wp) (u7 : ep ≤ th - m) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : o = 2 * e2 + zz) (u12 : x = e2 + wp) (u13 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf5 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  first
  | omega
  | rcases (show a ≤ (0:ℤ) ∨ (1:ℤ) ≤ a by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]
    · rcases (show ep ≤ (-1:ℤ) ∨ (0:ℤ) ≤ ep by omega) with split1|split1
      · rcases (show g ≤ (-1:ℤ) ∨ (0:ℤ) ≤ g by omega) with split2|split2
        · rcases (show ep ≤ (-3:ℤ) ∨ (-2:ℤ) ≤ ep by omega) with split3|split3
          · rcases (show g ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ g by omega) with split4|split4
            · rcases (show ep ≤ (-5:ℤ) ∨ (-4:ℤ) ≤ ep by omega) with split5|split5
              · rcases (show g ≤ (-3:ℤ) ∨ (-2:ℤ) ≤ g by omega) with split6|split6
                · rcases (show ep ≤ (-7:ℤ) ∨ (-6:ℤ) ≤ ep by omega) with split7|split7
                  · rcases (show g ≤ (-4:ℤ) ∨ (-3:ℤ) ≤ g by omega) with split8|split8
                    · rcases (show ep ≤ (-9:ℤ) ∨ (-8:ℤ) ≤ ep by omega) with split9|split9
                      · rcases (show g ≤ (-5:ℤ) ∨ (-4:ℤ) ≤ g by omega) with split10|split10
                        · rcases (show ep ≤ (-11:ℤ) ∨ (-10:ℤ) ≤ ep by omega) with split11|split11
                          · rcases (show g ≤ (-6:ℤ) ∨ (-5:ℤ) ≤ g by omega) with split12|split12
                            · rcases (show ep ≤ (-13:ℤ) ∨ (-12:ℤ) ≤ ep by omega) with split13|split13
                              · rcases (show g ≤ (-7:ℤ) ∨ (-6:ℤ) ≤ g by omega) with split14|split14
                                · rcases (show ep ≤ (-15:ℤ) ∨ (-14:ℤ) ≤ ep by omega) with split15|split15
                                  · rcases (show g ≤ (-8:ℤ) ∨ (-7:ℤ) ≤ g by omega) with split16|split16
                                    · rcases (show ep ≤ (-17:ℤ) ∨ (-16:ℤ) ≤ ep by omega) with split17|split17
                                      · rcases (show g ≤ (-9:ℤ) ∨ (-8:ℤ) ≤ g by omega) with split18|split18
                                        · rcases (show ep ≤ (-19:ℤ) ∨ (-18:ℤ) ≤ ep by omega) with split19|split19
                                          · rcases (show g ≤ (-10:ℤ) ∨ (-9:ℤ) ≤ g by omega) with split20|split20
                                            · rcases (show ep ≤ (-21:ℤ) ∨ (-20:ℤ) ≤ ep by omega) with split21|split21
                                              · rcases (show g ≤ (-11:ℤ) ∨ (-10:ℤ) ≤ g by omega) with split22|split22
                                                · rcases (show ep ≤ (-23:ℤ) ∨ (-22:ℤ) ≤ ep by omega) with split23|split23
                                                  · rcases (show g ≤ (-12:ℤ) ∨ (-11:ℤ) ≤ g by omega) with split24|split24
                                                    · rcases (show ep ≤ (-25:ℤ) ∨ (-24:ℤ) ≤ ep by omega) with split25|split25
                                                      · rcases (show g ≤ (-13:ℤ) ∨ (-12:ℤ) ≤ g by omega) with split26|split26
                                                        · rcases (show ep ≤ (-27:ℤ) ∨ (-26:ℤ) ≤ ep by omega) with split27|split27
                                                          · rcases (show g ≤ (-14:ℤ) ∨ (-13:ℤ) ≤ g by omega) with split28|split28
                                                            · rcases (show ep ≤ (-29:ℤ) ∨ (-28:ℤ) ≤ ep by omega) with split29|split29
                                                              · rcases (show g ≤ (-15:ℤ) ∨ (-14:ℤ) ≤ g by omega) with split30|split30
                                                                · rcases (show ep ≤ (-31:ℤ) ∨ (-30:ℤ) ≤ ep by omega) with split31|split31
                                                                  · rcases (show g ≤ (-16:ℤ) ∨ (-15:ℤ) ≤ g by omega) with split32|split32
                                                                    · grind
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                  · rcases (show R ≤ (14:ℤ) ∨ (15:ℤ) ≤ R by omega) with split32|split32
                                                                    · grind
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                              · rcases (show R ≤ (13:ℤ) ∨ (14:ℤ) ≤ R by omega) with split30|split30
                                                                · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split31|split31
                                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31]
                                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31]
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                          · rcases (show R ≤ (12:ℤ) ∨ (13:ℤ) ≤ R by omega) with split28|split28
                                                            · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split29|split29
                                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29]
                                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29]
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                      · rcases (show R ≤ (11:ℤ) ∨ (12:ℤ) ≤ R by omega) with split26|split26
                                                        · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split27|split27
                                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27]
                                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27]
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                  · rcases (show R ≤ (10:ℤ) ∨ (11:ℤ) ≤ R by omega) with split24|split24
                                                    · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split25|split25
                                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25]
                                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25]
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                              · rcases (show R ≤ (9:ℤ) ∨ (10:ℤ) ≤ R by omega) with split22|split22
                                                · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split23|split23
                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23]
                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23]
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                          · rcases (show R ≤ (8:ℤ) ∨ (9:ℤ) ≤ R by omega) with split20|split20
                                            · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split21|split21
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21]
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21]
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                      · rcases (show R ≤ (7:ℤ) ∨ (8:ℤ) ≤ R by omega) with split18|split18
                                        · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split19|split19
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                  · rcases (show R ≤ (6:ℤ) ∨ (7:ℤ) ≤ R by omega) with split16|split16
                                    · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split17|split17
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17]
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17]
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                              · rcases (show R ≤ (5:ℤ) ∨ (6:ℤ) ≤ R by omega) with split14|split14
                                · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split15|split15
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                          · rcases (show R ≤ (4:ℤ) ∨ (5:ℤ) ≤ R by omega) with split12|split12
                            · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split13|split13
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                      · rcases (show R ≤ (3:ℤ) ∨ (4:ℤ) ≤ R by omega) with split10|split10
                        · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split11|split11
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                  · rcases (show R ≤ (2:ℤ) ∨ (3:ℤ) ≤ R by omega) with split8|split8
                    · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split9|split9
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6]
              · rcases (show R ≤ (1:ℤ) ∨ (2:ℤ) ≤ R by omega) with split6|split6
                · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split7|split7
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7]
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7]
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4]
          · rcases (show R ≤ (0:ℤ) ∨ (1:ℤ) ≤ R by omega) with split4|split4
            · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split5|split5
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2]
      · rcases (show loss ≤ (0:ℤ) ∨ (1:ℤ) ≤ loss by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2]
        · rcases (show R ≤ (-1:ℤ) ∨ (0:ℤ) ≤ R by omega) with split3|split3
          · rcases (show ep ≤ (1:ℤ) ∨ (2:ℤ) ≤ ep by omega) with split4|split4
            · rcases (show g ≤ (0:ℤ) ∨ (1:ℤ) ≤ g by omega) with split5|split5
              · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split6|split6
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6]
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5]
            · rcases (show R ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ R by omega) with split5|split5
              · rcases (show ep ≤ (3:ℤ) ∨ (4:ℤ) ≤ ep by omega) with split6|split6
                · rcases (show g ≤ (1:ℤ) ∨ (2:ℤ) ≤ g by omega) with split7|split7
                  · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split8|split8
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7]
                · rcases (show R ≤ (-3:ℤ) ∨ (-2:ℤ) ≤ R by omega) with split7|split7
                  · rcases (show ep ≤ (5:ℤ) ∨ (6:ℤ) ≤ ep by omega) with split8|split8
                    · rcases (show g ≤ (2:ℤ) ∨ (3:ℤ) ≤ g by omega) with split9|split9
                      · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split10|split10
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                    · rcases (show R ≤ (-4:ℤ) ∨ (-3:ℤ) ≤ R by omega) with split9|split9
                      · rcases (show ep ≤ (7:ℤ) ∨ (8:ℤ) ≤ ep by omega) with split10|split10
                        · rcases (show g ≤ (3:ℤ) ∨ (4:ℤ) ≤ g by omega) with split11|split11
                          · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split12|split12
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                        · rcases (show R ≤ (-5:ℤ) ∨ (-4:ℤ) ≤ R by omega) with split11|split11
                          · rcases (show ep ≤ (9:ℤ) ∨ (10:ℤ) ≤ ep by omega) with split12|split12
                            · rcases (show g ≤ (4:ℤ) ∨ (5:ℤ) ≤ g by omega) with split13|split13
                              · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split14|split14
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                            · rcases (show R ≤ (-6:ℤ) ∨ (-5:ℤ) ≤ R by omega) with split13|split13
                              · rcases (show ep ≤ (11:ℤ) ∨ (12:ℤ) ≤ ep by omega) with split14|split14
                                · rcases (show g ≤ (5:ℤ) ∨ (6:ℤ) ≤ g by omega) with split15|split15
                                  · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split16|split16
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                                · rcases (show R ≤ (-7:ℤ) ∨ (-6:ℤ) ≤ R by omega) with split15|split15
                                  · rcases (show ep ≤ (13:ℤ) ∨ (14:ℤ) ≤ ep by omega) with split16|split16
                                    · rcases (show g ≤ (6:ℤ) ∨ (7:ℤ) ≤ g by omega) with split17|split17
                                      · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split18|split18
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17]
                                    · rcases (show R ≤ (-8:ℤ) ∨ (-7:ℤ) ≤ R by omega) with split17|split17
                                      · rcases (show ep ≤ (15:ℤ) ∨ (16:ℤ) ≤ ep by omega) with split18|split18
                                        · rcases (show g ≤ (7:ℤ) ∨ (8:ℤ) ≤ g by omega) with split19|split19
                                          · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split20|split20
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                        · rcases (show R ≤ (-9:ℤ) ∨ (-8:ℤ) ≤ R by omega) with split19|split19
                                          · rcases (show ep ≤ (17:ℤ) ∨ (18:ℤ) ≤ ep by omega) with split20|split20
                                            · rcases (show g ≤ (8:ℤ) ∨ (9:ℤ) ≤ g by omega) with split21|split21
                                              · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split22|split22
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21]
                                            · rcases (show R ≤ (-10:ℤ) ∨ (-9:ℤ) ≤ R by omega) with split21|split21
                                              · rcases (show ep ≤ (19:ℤ) ∨ (20:ℤ) ≤ ep by omega) with split22|split22
                                                · rcases (show g ≤ (9:ℤ) ∨ (10:ℤ) ≤ g by omega) with split23|split23
                                                  · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split24|split24
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23]
                                                · rcases (show R ≤ (-11:ℤ) ∨ (-10:ℤ) ≤ R by omega) with split23|split23
                                                  · rcases (show ep ≤ (21:ℤ) ∨ (22:ℤ) ≤ ep by omega) with split24|split24
                                                    · rcases (show g ≤ (10:ℤ) ∨ (11:ℤ) ≤ g by omega) with split25|split25
                                                      · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split26|split26
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25]
                                                    · rcases (show R ≤ (-12:ℤ) ∨ (-11:ℤ) ≤ R by omega) with split25|split25
                                                      · rcases (show ep ≤ (23:ℤ) ∨ (24:ℤ) ≤ ep by omega) with split26|split26
                                                        · rcases (show g ≤ (11:ℤ) ∨ (12:ℤ) ≤ g by omega) with split27|split27
                                                          · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split28|split28
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27]
                                                        · rcases (show R ≤ (-13:ℤ) ∨ (-12:ℤ) ≤ R by omega) with split27|split27
                                                          · rcases (show ep ≤ (25:ℤ) ∨ (26:ℤ) ≤ ep by omega) with split28|split28
                                                            · rcases (show g ≤ (12:ℤ) ∨ (13:ℤ) ≤ g by omega) with split29|split29
                                                              · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split30|split30
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29]
                                                            · rcases (show R ≤ (-14:ℤ) ∨ (-13:ℤ) ≤ R by omega) with split29|split29
                                                              · rcases (show ep ≤ (27:ℤ) ∨ (28:ℤ) ≤ ep by omega) with split30|split30
                                                                · rcases (show g ≤ (13:ℤ) ∨ (14:ℤ) ≤ g by omega) with split31|split31
                                                                  · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split32|split32
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31]
                                                                · rcases (show R ≤ (-15:ℤ) ∨ (-14:ℤ) ≤ R by omega) with split31|split31
                                                                  · rcases (show ep ≤ (29:ℤ) ∨ (30:ℤ) ≤ ep by omega) with split32|split32
                                                                    · grind
                                                                    · grind
                                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31]
                                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29]
                                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27]
                                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25]
                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23]
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21]
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17]
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3]

private theorem transportLeaf6 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ wp) (u4 : 0 ≤ zd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf7 {o g1 P wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : o = 2 * e2 + zz) (u12 : x = e2 + wp) (u13 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf8 {o g1 P wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ o) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : P = e2 + 2 * wp) (u7 : ep ≤ th - m) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : o = 2 * e2 + zz) (u12 : x = e2 + wp) (u13 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf9 {a h o g g1 zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep chg az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ wp) (u4 : 0 ≤ zd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u8 : P = e2 + 2 * wp) (u9 : Vv = kr - 2 * x) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g1 = 0) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : m ≤ 2 * th) (u17 : o = 2 * e2 + zz) (u18 : sc = k + R - g1) (u19 : th - m - a = 2 * R) (u20 : th = o + 2 * g) (u21 : wp = g + zd) (u22 : x = e2 + wp) (u23 : yy ≤ 1) (u24 : zz = 1) : False := by
  first
  | omega
  | rcases (show P ≤ (-1:ℤ) ∨ (0:ℤ) ≤ P by omega) with split0|split0
    · rcases (show az ≤ (-1:ℤ) ∨ (0:ℤ) ≤ az by omega) with split1|split1
      · rcases (show Vv ≤ (0:ℤ) ∨ (1:ℤ) ≤ Vv by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2]
        · rcases (show sc ≤ (0:ℤ) ∨ (1:ℤ) ≤ sc by omega) with split3|split3
          · rcases (show chg ≤ (0:ℤ) ∨ (1:ℤ) ≤ chg by omega) with split4|split4
            · rcases (show x ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ x by omega) with split5|split5
              · rcases (show az ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ az by omega) with split6|split6
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6]
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1]
    · rcases (show az ≤ (0:ℤ) ∨ (1:ℤ) ≤ az by omega) with split1|split1
      · rcases (show g ≤ (0:ℤ) ∨ (1:ℤ) ≤ g by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2]
      · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2]

private theorem transportLeaf10 {o g g1 P wp m zz e2 k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ m) (u5 : 0 ≤ o) (u6 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u7 : 2 * ep ≤ k) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf11 {h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 0 ≤ th - ep - h) (u6 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u7 : 2 * ep ≤ k) (u8 : 2 * pb - (th - ep - h) = 0) (u9 : P = e2 + 2 * wp) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf12 {h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 0 ≤ th - ep - h) (u6 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u7 : 2 * ep ≤ k) (u8 : 2 * pb - (th - ep - h) = 1) (u9 : P = e2 + 2 * wp) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  first
  | omega
  | rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0]

private theorem transportLeaf13 {a h o g g1 zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep chg az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ h) (u4 : 0 ≤ zd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u8 : P = e2 + 2 * wp) (u9 : Vv = kr - 2 * x) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g + zd ≤ wp) (u13 : g1 = 0) (u14 : k = 2 * kr) (u15 : loss = -(o + 2 * fw)) (u16 : loss ≤ 2 * m - th) (u17 : m ≤ 2 * th) (u18 : o = 2 * e2 + zz) (u19 : sc = k + R - g1) (u20 : th - m - a = 2 * R) (u21 : th = o + 2 * g) (u22 : x = e2 + wp) (u23 : yy ≤ 1) (u24 : zz = 1) : False := by
  first
  | omega
  | rcases (show P ≤ (-1:ℤ) ∨ (0:ℤ) ≤ P by omega) with split0|split0
    · rcases (show az ≤ (-1:ℤ) ∨ (0:ℤ) ≤ az by omega) with split1|split1
      · rcases (show Vv ≤ (0:ℤ) ∨ (1:ℤ) ≤ Vv by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2]
        · rcases (show sc ≤ (0:ℤ) ∨ (1:ℤ) ≤ sc by omega) with split3|split3
          · rcases (show x ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ x by omega) with split4|split4
            · rcases (show az ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ az by omega) with split5|split5
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1]
    · rcases (show az ≤ (0:ℤ) ∨ (1:ℤ) ≤ az by omega) with split1|split1
      · rcases (show wp ≤ (0:ℤ) ∨ (1:ℤ) ≤ wp by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2]
      · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2]

private theorem transportLeaf14 {a o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 0 ≤ chg) (u3 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : H = 16) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : g - R - pb ≤ P) (u9 : g1 = H) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : o = 2 * e2 + zz) (u13 : pb = 0) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zd = 0) (u19 : zz = 0) : False := by
  first
  | omega
  | rcases (show x ≤ (5:ℤ) ∨ (6:ℤ) ≤ x by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]

private theorem transportLeaf15 {a h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 0 ≤ chg) (u3 : 0 ≤ h) (u4 : 0 ≤ th - ep - h) (u5 : 0 ≤ zd) (u6 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u7 : 2 * ep ≤ k) (u8 : 2 * pb - (th - ep - h) = 0) (u9 : H = 16) (u10 : P = e2 + 2 * wp) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g + zd) (u20 : x = e2 + wp) (u21 : zz = 0) : False := by
  first
  | omega
  | rcases (show chg ≤ (4:ℤ) ∨ (5:ℤ) ≤ chg by omega) with split0|split0
    · rcases (show x ≤ (5:ℤ) ∨ (6:ℤ) ≤ x by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, split0, split1]
      · rcases (show R ≤ (-7:ℤ) ∨ (-6:ℤ) ≤ R by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, split0, split1, split2]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, split0, split1, split2]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, split0]

private theorem transportLeaf16 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ th - ep - h) (u4 : 0 ≤ zd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : H = 16) (u9 : P = e2 + 2 * wp) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  first
  | omega
  | rcases (show pb ≤ (0:ℤ) ∨ (1:ℤ) ≤ pb by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]

private theorem transportLeaf17 {o g1 yd P wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g1) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : P = e2 + 2 * wp) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : o = 2 * e2 + zz) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf18 {a h o g1 yd P wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : H = 16) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th - m - a = 2 * R) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf19 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : P = e2 + 2 * wp) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf20 {a h o g g1 yd zd P wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : H = 16) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf21 {o g g1 zd P wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ g1) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ zd) (u6 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u7 : 2 * H ≤ g1) (u8 : 2 * ep ≤ k) (u9 : P = e2 + 2 * wp) (u10 : fw = wp + (R - g1)) (u11 : g1 - H ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 0) (u14 : o = 2 * e2 + zz) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf22 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ g1) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * H ≤ g1) (u7 : 2 * ep ≤ k) (u8 : P = e2 + 2 * wp) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 - H ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf23 {o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : pb = 0) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf24 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 0 ≤ zd) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 0) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g + zd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf25 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 0 ≤ zd) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g + zd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf26 {o g1 yd P wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g1) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * H ≤ g1) (u7 : 2 * ep ≤ k) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf27 {o g1 yd P wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g1) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : P = e2 + 2 * wp) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf28 {a h o g1 yd P wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : H = 16) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g1 - H ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th - m - a = 2 * R) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf29 {o g1 P wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ g1) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * H ≤ g1) (u7 : 2 * ep ≤ k) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf30 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ g1) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * H ≤ g1) (u7 : 2 * ep ≤ k) (u8 : P = e2 + 2 * wp) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g + zd ≤ wp) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf31 {a h o g g1 yd zd P wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * H ≤ g1) (u7 : 2 * ep ≤ k) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : m ≤ 2 * th) (u17 : o = 2 * e2 + zz) (u18 : th - m - a = 2 * R) (u19 : th = o + 2 * g) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf32 {a o g g1 zd P wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : P = e2 + 2 * wp) (u6 : a = 0) (u7 : fw = wp + (R - g1)) (u8 : g1 = 0) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf33 {a o g1 P wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ o) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : P = e2 + 2 * wp) (u7 : a = 0) (u8 : fw = wp + (R - g1)) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th - m - a = 2 * R) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf34 {o g g1 zd P wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ zd) (u6 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u7 : 2 * ep ≤ k) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf35 {a o g g1 zd P wp m zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a + zz + 4 * sc) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ m) (u5 : 0 ≤ o) (u6 : 0 ≤ zd) (u7 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a = 0) (u10 : ep ≤ a + 2 * R) (u11 : fw = wp + (R - g1)) (u12 : g + zd ≤ wp) (u13 : g1 = 0) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf36 {a o g g1 zd P wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : P = e2 + 2 * wp) (u6 : a = 0) (u7 : fw = wp + (R - g1)) (u8 : g + zd ≤ wp) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf37 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep chg H az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u6 : H = 16) (u7 : P = e2 + 2 * wp) (u8 : Vv = kr - 2 * x) (u9 : a = 0) (u10 : fw = wp + (R - g1)) (u11 : g1 = H) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th - m - a = 2 * R) (u19 : th = o + 2 * g) (u20 : wp = g + zd) (u21 : x = e2 + wp) (u22 : zz = 1) : False := by
  first
  | omega
  | rcases (show x ≤ (4:ℤ) ∨ (5:ℤ) ≤ x by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0]
    · rcases (show R ≤ (-6:ℤ) ∨ (-5:ℤ) ≤ R by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1]
      · rcases (show zd ≤ (0:ℤ) ∨ (1:ℤ) ≤ zd by omega) with split2|split2
        · rcases (show Vv ≤ (2:ℤ) ∨ (3:ℤ) ≤ Vv by omega) with split3|split3
          · rcases (show az ≤ (5:ℤ) ∨ (6:ℤ) ≤ az by omega) with split4|split4
            · rcases (show R ≤ (-5:ℤ) ∨ (-4:ℤ) ≤ R by omega) with split5|split5
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2]

private theorem transportLeaf38 {a o g1 yd P wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : P = e2 + 2 * wp) (u8 : a = 0) (u9 : fw = wp + (R - g1)) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th - m - a = 2 * R) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf39 {a o g g1 yd zd P wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : H = 16) (u7 : P = e2 + 2 * wp) (u8 : a = 0) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf40 {o g1 P wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ g1) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * H ≤ g1) (u7 : 2 * ep ≤ k) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf41 {o g1 P wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ g1) (u3 : 0 ≤ o) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : P = e2 + 2 * wp) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf42 {a o g g1 zd P wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : H = 16) (u6 : P = e2 + 2 * wp) (u7 : a = 0) (u8 : fw = wp + (R - g1)) (u9 : g1 - H ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf43 {a o g g1 yd zd P wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : H = 16) (u8 : P = e2 + 2 * wp) (u9 : a = 0) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf44 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g1) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 0 ≤ yd) (u6 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u7 : 2 * ep ≤ k) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  first
  | omega
  | rcases (show a ≤ (0:ℤ) ∨ (1:ℤ) ≤ a by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]
    · rcases (show ep ≤ (-1:ℤ) ∨ (0:ℤ) ≤ ep by omega) with split1|split1
      · rcases (show g ≤ (-1:ℤ) ∨ (0:ℤ) ≤ g by omega) with split2|split2
        · rcases (show ep ≤ (-3:ℤ) ∨ (-2:ℤ) ≤ ep by omega) with split3|split3
          · rcases (show g ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ g by omega) with split4|split4
            · rcases (show ep ≤ (-5:ℤ) ∨ (-4:ℤ) ≤ ep by omega) with split5|split5
              · rcases (show g ≤ (-3:ℤ) ∨ (-2:ℤ) ≤ g by omega) with split6|split6
                · rcases (show ep ≤ (-7:ℤ) ∨ (-6:ℤ) ≤ ep by omega) with split7|split7
                  · rcases (show g ≤ (-4:ℤ) ∨ (-3:ℤ) ≤ g by omega) with split8|split8
                    · rcases (show ep ≤ (-9:ℤ) ∨ (-8:ℤ) ≤ ep by omega) with split9|split9
                      · rcases (show g ≤ (-5:ℤ) ∨ (-4:ℤ) ≤ g by omega) with split10|split10
                        · rcases (show ep ≤ (-11:ℤ) ∨ (-10:ℤ) ≤ ep by omega) with split11|split11
                          · rcases (show g ≤ (-6:ℤ) ∨ (-5:ℤ) ≤ g by omega) with split12|split12
                            · rcases (show ep ≤ (-13:ℤ) ∨ (-12:ℤ) ≤ ep by omega) with split13|split13
                              · rcases (show g ≤ (-7:ℤ) ∨ (-6:ℤ) ≤ g by omega) with split14|split14
                                · rcases (show ep ≤ (-15:ℤ) ∨ (-14:ℤ) ≤ ep by omega) with split15|split15
                                  · rcases (show g ≤ (-8:ℤ) ∨ (-7:ℤ) ≤ g by omega) with split16|split16
                                    · rcases (show ep ≤ (-17:ℤ) ∨ (-16:ℤ) ≤ ep by omega) with split17|split17
                                      · rcases (show g ≤ (-9:ℤ) ∨ (-8:ℤ) ≤ g by omega) with split18|split18
                                        · rcases (show ep ≤ (-19:ℤ) ∨ (-18:ℤ) ≤ ep by omega) with split19|split19
                                          · rcases (show g ≤ (-10:ℤ) ∨ (-9:ℤ) ≤ g by omega) with split20|split20
                                            · rcases (show ep ≤ (-21:ℤ) ∨ (-20:ℤ) ≤ ep by omega) with split21|split21
                                              · rcases (show g ≤ (-11:ℤ) ∨ (-10:ℤ) ≤ g by omega) with split22|split22
                                                · rcases (show ep ≤ (-23:ℤ) ∨ (-22:ℤ) ≤ ep by omega) with split23|split23
                                                  · rcases (show g ≤ (-12:ℤ) ∨ (-11:ℤ) ≤ g by omega) with split24|split24
                                                    · rcases (show ep ≤ (-25:ℤ) ∨ (-24:ℤ) ≤ ep by omega) with split25|split25
                                                      · rcases (show g ≤ (-13:ℤ) ∨ (-12:ℤ) ≤ g by omega) with split26|split26
                                                        · rcases (show ep ≤ (-27:ℤ) ∨ (-26:ℤ) ≤ ep by omega) with split27|split27
                                                          · rcases (show g ≤ (-14:ℤ) ∨ (-13:ℤ) ≤ g by omega) with split28|split28
                                                            · rcases (show ep ≤ (-29:ℤ) ∨ (-28:ℤ) ≤ ep by omega) with split29|split29
                                                              · rcases (show g ≤ (-15:ℤ) ∨ (-14:ℤ) ≤ g by omega) with split30|split30
                                                                · rcases (show ep ≤ (-31:ℤ) ∨ (-30:ℤ) ≤ ep by omega) with split31|split31
                                                                  · rcases (show g ≤ (-16:ℤ) ∨ (-15:ℤ) ≤ g by omega) with split32|split32
                                                                    · grind
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                  · rcases (show R ≤ (14:ℤ) ∨ (15:ℤ) ≤ R by omega) with split32|split32
                                                                    · grind
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                              · rcases (show R ≤ (13:ℤ) ∨ (14:ℤ) ≤ R by omega) with split30|split30
                                                                · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split31|split31
                                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31]
                                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31]
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                          · rcases (show R ≤ (12:ℤ) ∨ (13:ℤ) ≤ R by omega) with split28|split28
                                                            · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split29|split29
                                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29]
                                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29]
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                      · rcases (show R ≤ (11:ℤ) ∨ (12:ℤ) ≤ R by omega) with split26|split26
                                                        · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split27|split27
                                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27]
                                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27]
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                  · rcases (show R ≤ (10:ℤ) ∨ (11:ℤ) ≤ R by omega) with split24|split24
                                                    · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split25|split25
                                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25]
                                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25]
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                              · rcases (show R ≤ (9:ℤ) ∨ (10:ℤ) ≤ R by omega) with split22|split22
                                                · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split23|split23
                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23]
                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23]
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                          · rcases (show R ≤ (8:ℤ) ∨ (9:ℤ) ≤ R by omega) with split20|split20
                                            · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split21|split21
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21]
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21]
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                      · rcases (show R ≤ (7:ℤ) ∨ (8:ℤ) ≤ R by omega) with split18|split18
                                        · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split19|split19
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                  · rcases (show R ≤ (6:ℤ) ∨ (7:ℤ) ≤ R by omega) with split16|split16
                                    · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split17|split17
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17]
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17]
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                              · rcases (show R ≤ (5:ℤ) ∨ (6:ℤ) ≤ R by omega) with split14|split14
                                · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split15|split15
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                          · rcases (show R ≤ (4:ℤ) ∨ (5:ℤ) ≤ R by omega) with split12|split12
                            · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split13|split13
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                      · rcases (show R ≤ (3:ℤ) ∨ (4:ℤ) ≤ R by omega) with split10|split10
                        · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split11|split11
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                  · rcases (show R ≤ (2:ℤ) ∨ (3:ℤ) ≤ R by omega) with split8|split8
                    · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split9|split9
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6]
              · rcases (show R ≤ (1:ℤ) ∨ (2:ℤ) ≤ R by omega) with split6|split6
                · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split7|split7
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7]
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7]
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4]
          · rcases (show R ≤ (0:ℤ) ∨ (1:ℤ) ≤ R by omega) with split4|split4
            · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split5|split5
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2]
      · rcases (show loss ≤ (0:ℤ) ∨ (1:ℤ) ≤ loss by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2]
        · rcases (show R ≤ (-1:ℤ) ∨ (0:ℤ) ≤ R by omega) with split3|split3
          · rcases (show ep ≤ (1:ℤ) ∨ (2:ℤ) ≤ ep by omega) with split4|split4
            · rcases (show g ≤ (0:ℤ) ∨ (1:ℤ) ≤ g by omega) with split5|split5
              · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split6|split6
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6]
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5]
            · rcases (show R ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ R by omega) with split5|split5
              · rcases (show ep ≤ (3:ℤ) ∨ (4:ℤ) ≤ ep by omega) with split6|split6
                · rcases (show g ≤ (1:ℤ) ∨ (2:ℤ) ≤ g by omega) with split7|split7
                  · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split8|split8
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7]
                · rcases (show R ≤ (-3:ℤ) ∨ (-2:ℤ) ≤ R by omega) with split7|split7
                  · rcases (show ep ≤ (5:ℤ) ∨ (6:ℤ) ≤ ep by omega) with split8|split8
                    · rcases (show g ≤ (2:ℤ) ∨ (3:ℤ) ≤ g by omega) with split9|split9
                      · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split10|split10
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                    · rcases (show R ≤ (-4:ℤ) ∨ (-3:ℤ) ≤ R by omega) with split9|split9
                      · rcases (show ep ≤ (7:ℤ) ∨ (8:ℤ) ≤ ep by omega) with split10|split10
                        · rcases (show g ≤ (3:ℤ) ∨ (4:ℤ) ≤ g by omega) with split11|split11
                          · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split12|split12
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                        · rcases (show R ≤ (-5:ℤ) ∨ (-4:ℤ) ≤ R by omega) with split11|split11
                          · rcases (show ep ≤ (9:ℤ) ∨ (10:ℤ) ≤ ep by omega) with split12|split12
                            · rcases (show g ≤ (4:ℤ) ∨ (5:ℤ) ≤ g by omega) with split13|split13
                              · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split14|split14
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                            · rcases (show R ≤ (-6:ℤ) ∨ (-5:ℤ) ≤ R by omega) with split13|split13
                              · rcases (show ep ≤ (11:ℤ) ∨ (12:ℤ) ≤ ep by omega) with split14|split14
                                · rcases (show g ≤ (5:ℤ) ∨ (6:ℤ) ≤ g by omega) with split15|split15
                                  · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split16|split16
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                                · rcases (show R ≤ (-7:ℤ) ∨ (-6:ℤ) ≤ R by omega) with split15|split15
                                  · rcases (show ep ≤ (13:ℤ) ∨ (14:ℤ) ≤ ep by omega) with split16|split16
                                    · rcases (show g ≤ (6:ℤ) ∨ (7:ℤ) ≤ g by omega) with split17|split17
                                      · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split18|split18
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17]
                                    · rcases (show R ≤ (-8:ℤ) ∨ (-7:ℤ) ≤ R by omega) with split17|split17
                                      · rcases (show ep ≤ (15:ℤ) ∨ (16:ℤ) ≤ ep by omega) with split18|split18
                                        · rcases (show g ≤ (7:ℤ) ∨ (8:ℤ) ≤ g by omega) with split19|split19
                                          · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split20|split20
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                        · rcases (show R ≤ (-9:ℤ) ∨ (-8:ℤ) ≤ R by omega) with split19|split19
                                          · rcases (show ep ≤ (17:ℤ) ∨ (18:ℤ) ≤ ep by omega) with split20|split20
                                            · rcases (show g ≤ (8:ℤ) ∨ (9:ℤ) ≤ g by omega) with split21|split21
                                              · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split22|split22
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21]
                                            · rcases (show R ≤ (-10:ℤ) ∨ (-9:ℤ) ≤ R by omega) with split21|split21
                                              · rcases (show ep ≤ (19:ℤ) ∨ (20:ℤ) ≤ ep by omega) with split22|split22
                                                · rcases (show g ≤ (9:ℤ) ∨ (10:ℤ) ≤ g by omega) with split23|split23
                                                  · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split24|split24
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23]
                                                · rcases (show R ≤ (-11:ℤ) ∨ (-10:ℤ) ≤ R by omega) with split23|split23
                                                  · rcases (show ep ≤ (21:ℤ) ∨ (22:ℤ) ≤ ep by omega) with split24|split24
                                                    · rcases (show g ≤ (10:ℤ) ∨ (11:ℤ) ≤ g by omega) with split25|split25
                                                      · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split26|split26
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25]
                                                    · rcases (show R ≤ (-12:ℤ) ∨ (-11:ℤ) ≤ R by omega) with split25|split25
                                                      · rcases (show ep ≤ (23:ℤ) ∨ (24:ℤ) ≤ ep by omega) with split26|split26
                                                        · rcases (show g ≤ (11:ℤ) ∨ (12:ℤ) ≤ g by omega) with split27|split27
                                                          · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split28|split28
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27]
                                                        · rcases (show R ≤ (-13:ℤ) ∨ (-12:ℤ) ≤ R by omega) with split27|split27
                                                          · rcases (show ep ≤ (25:ℤ) ∨ (26:ℤ) ≤ ep by omega) with split28|split28
                                                            · rcases (show g ≤ (12:ℤ) ∨ (13:ℤ) ≤ g by omega) with split29|split29
                                                              · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split30|split30
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29]
                                                            · rcases (show R ≤ (-14:ℤ) ∨ (-13:ℤ) ≤ R by omega) with split29|split29
                                                              · rcases (show ep ≤ (27:ℤ) ∨ (28:ℤ) ≤ ep by omega) with split30|split30
                                                                · rcases (show g ≤ (13:ℤ) ∨ (14:ℤ) ≤ g by omega) with split31|split31
                                                                  · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split32|split32
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31]
                                                                · rcases (show R ≤ (-15:ℤ) ∨ (-14:ℤ) ≤ R by omega) with split31|split31
                                                                  · rcases (show ep ≤ (29:ℤ) ∨ (30:ℤ) ≤ ep by omega) with split32|split32
                                                                    · grind
                                                                    · grind
                                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31]
                                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29]
                                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27]
                                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25]
                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23]
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21]
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17]
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3]

private theorem transportLeaf45 {a o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 1 ≤ a) (u3 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : H = 16) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : g - R - pb ≤ P) (u9 : g1 = H) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : o = 2 * e2 + zz) (u13 : pb = 0) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zd = 0) (u19 : zz = 1) : False := by
  first
  | omega
  | rcases (show x ≤ (5:ℤ) ∨ (6:ℤ) ≤ x by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]

private theorem transportLeaf46 {a h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 1 ≤ a) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : H = 16) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zd = 0) (u20 : zz = 1) : False := by
  first
  | omega
  | rcases (show x ≤ (5:ℤ) ∨ (6:ℤ) ≤ x by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0]

private theorem transportLeaf47 {a h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 1 ≤ a) (u3 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 1) (u6 : H = 16) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 - H ≤ chg) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zd = 0) (u20 : zz = 1) : False := by
  first
  | omega
  | rcases (show x ≤ (5:ℤ) ∨ (6:ℤ) ≤ x by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0]

private theorem transportLeaf48 {a h o g1 yd P wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : H = 16) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th - m - a = 2 * R) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf49 {a h o g g1 yd zd P wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : H = 16) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf50 {a h o g1 P wp m yy zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ g1) (u3 : 0 ≤ h) (u4 : 0 ≤ m) (u5 : 1 ≤ a) (u6 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u7 : 2 * H ≤ g1) (u8 : 2 * ep ≤ k) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 0) (u15 : o = 2 * e2 + zz) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf51 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 1 ≤ a) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 - H ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : pb = 0) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zd = 0) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf52 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ zd) (u3 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : H = 16) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 - H ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf53 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ zd) (u3 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : H = 16) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 - H ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf54 {a h o g1 yd P wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * H ≤ g1) (u7 : 2 * ep ≤ k) (u8 : H = 16) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th - m - a = 2 * R) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf55 {a h o g g1 yd zd P wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : H = 16) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf56 {a o g g1 zd P wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (-1) + 1 ≤ 24 * (g1 - R)) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : P = e2 + 2 * wp) (u6 : a = 1) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 0) (u10 : m + 4 ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf57 {a o g g1 zd P wp m zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ m) (u3 : 0 ≤ zd) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (-1) + 1 ≤ 24 * (g1 - R)) (u5 : 18 ≤ a + zz + 4 * sc) (u6 : P = e2 + 2 * wp) (u7 : a = 1) (u8 : ep ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : m + 4 ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf58 {a o g g1 zd P wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (-1) + 1 ≤ 24 * (g1 - R)) (u5 : 18 ≤ a + zz + 4 * sc) (u6 : P = e2 + 2 * wp) (u7 : a = 1) (u8 : fw = wp + (R - g1)) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : m + 4 ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf59 {a o g1 P wp zz e2 k loss R fw x sc chg : ℤ} (u0 : 0 ≤ P) (u1 : 0 ≤ chg) (u2 : 0 ≤ o) (u3 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (-1) + 1 ≤ 24 * (g1 - R)) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : P = e2 + 2 * wp) (u6 : a = 1) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 0) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : x = e2 + wp) (u13 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf60 {a h o g1 yd P wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g1) (u3 : 0 ≤ yd) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (-1) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : 2 ≤ h) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : a = 1) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf61 {a h o g1 yd P wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g1) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (-1) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : 2 ≤ h) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : loss = -(o + 2 * fw)) (u12 : m + 4 ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf62 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ g) (u2 : 0 ≤ m) (u3 : 0 ≤ zd) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (-1) + 1 ≤ 24 * (g1 - R)) (u5 : 18 ≤ a + zz + 4 * sc) (u6 : 2 ≤ h) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : m + 4 ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf63 {a o g g1 zd P wp m zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (-1) + 1 ≤ 24 * (g1 - R)) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : P = e2 + 2 * wp) (u6 : a = 1) (u7 : ep ≤ a + 2 * R) (u8 : fw = wp + (R - g1)) (u9 : g + zd ≤ wp) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : m + 4 ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf64 {a h o g1 P wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ wp) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (-1) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : 2 ≤ h) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : m + 4 ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf65 {a h o g g1 zd P wp yy zz e2 k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (-1) + 1 ≤ 24 * (g1 - R)) (u5 : 18 ≤ a + zz + 4 * sc) (u6 : 2 ≤ h) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf66 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (-1) + 1 ≤ 24 * (g1 - R)) (u6 : 18 ≤ a + zz + 4 * sc) (u7 : 2 ≤ h) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf67 {a o g g1 zd P wp m zz e2 th k loss R fw x sc chg H : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ zd) (u2 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (-1) + 1 ≤ 24 * (g1 - R)) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : H = 16) (u5 : P = e2 + 2 * wp) (u6 : a = 1) (u7 : fw = wp + (R - g1)) (u8 : g1 = H) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : m + 4 ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf68 {a h o g1 yd P wp yy zz e2 k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ g1) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (-1) + 1 ≤ 24 * (g1 - R)) (u5 : 18 ≤ a + zz + 4 * sc) (u6 : 2 ≤ h) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf69 {a h o g1 yd P wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ m) (u4 : 0 ≤ yd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (-1) + 1 ≤ 24 * (g1 - R)) (u6 : 18 ≤ a + zz + 4 * sc) (u7 : 2 ≤ h) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : ep ≤ a + 2 * R) (u11 : fw = wp + (R - g1)) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf70 {a h o g1 yd P wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ g1) (u4 : 0 ≤ yd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (-1) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : 2 ≤ h) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : loss = -(o + 2 * fw)) (u12 : m + 4 ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf71 {a h o g g1 zd P wp yy zz e2 k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (-1) + 1 ≤ 24 * (g1 - R)) (u5 : 18 ≤ a + zz + 4 * sc) (u6 : 2 ≤ h) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf72 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (-1) + 1 ≤ 24 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : P = e2 + 2 * wp) (u6 : ep ≤ th - m) (u7 : fw = wp + (R - g1)) (u8 : g + zd ≤ wp) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : m + 4 ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th = o + 2 * g) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf73 {a h o g g1 yd zd P wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (-1) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : 2 ≤ h) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : a = 1) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : m + 4 ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf74 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g1) (u2 : 0 ≤ m) (u3 : 0 ≤ zd) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (-1) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g1 - H ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : m + 4 ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf75 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x sc ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ g1) (u3 : 0 ≤ zd) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (-1) + 1 ≤ 24 * (g1 - R)) (u5 : 18 ≤ a + zz + 4 * sc) (u6 : 2 * H ≤ g1) (u7 : 2 ≤ h) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : m + 4 ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th = o + 2 * g) (u19 : wp = g + zd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf76 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ zd) (u3 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (-1) + 1 ≤ 24 * (g1 - R)) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 ≤ h) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : a = 1) (u10 : fw = wp + (R - g1)) (u11 : g1 - H ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : m + 4 ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf77 {a h o g1 yd P wp yy zz e2 k loss R fw x sc chg H : ℤ} (u0 : 0 ≤ g1) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (-1) + 1 ≤ 24 * (g1 - R)) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 2 * H ≤ g1) (u6 : 2 ≤ h) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf78 {a h o g1 yd P wp m yy zz e2 k loss R fw x sc ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ yd) (u3 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (-1) + 1 ≤ 24 * (g1 - R)) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 2 * H ≤ g1) (u6 : 2 ≤ h) (u7 : H = 16) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : a = 1) (u11 : ep ≤ a + 2 * R) (u12 : fw = wp + (R - g1)) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : wp = g1 + yd) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf79 {a o g1 yd P wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (-1) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : P = e2 + 2 * wp) (u8 : a = 1) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : m + 4 ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf80 {a h o g1 P wp yy zz e2 k loss R fw x sc chg H : ℤ} (u0 : 0 ≤ P) (u1 : 0 ≤ g1) (u2 : 0 ≤ o) (u3 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (-1) + 1 ≤ 24 * (g1 - R)) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 2 * H ≤ g1) (u6 : 2 ≤ h) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf81 {a h o g1 P wp m yy zz e2 th k loss R fw x sc ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ o) (u3 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (-1) + 1 ≤ 24 * (g1 - R)) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 2 ≤ h) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : ep ≤ a + 2 * R) (u11 : ep ≤ th - m) (u12 : fw = wp + (R - g1)) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf82 {a h o g g1 yd zd P wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (-1) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 2 ≤ h) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : m + 4 ≤ 2 * th) (u17 : o = 2 * e2 + zz) (u18 : th - m - a = 2 * R) (u19 : th = o + 2 * g) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf83 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ m) (u3 : 0 ≤ zd) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf84 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u4 : 2 * ep - 2 ≤ k) (u5 : P = e2 + 2 * wp) (u6 : ep ≤ th - m) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th + 2) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf85 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ zd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep - 2 ≤ k) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th + 2) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th - m - 1 - a = 2 * R) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf86 {a h o g1 yd P wp m yy zz e2 k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ chg) (u4 : 0 ≤ g1) (u5 : 0 ≤ m) (u6 : 0 ≤ yd) (u7 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u8 : 2 * ep - 2 ≤ k) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2) (u14 : o = 2 * e2 + zz) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  first
  | omega
  | rcases (show e2 ≤ (-1:ℤ) ∨ (0:ℤ) ≤ e2 by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0]

private theorem transportLeaf87 {a h o g1 P wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ P) (u4 : 0 ≤ chg) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : ep - 1 ≤ a + 2 * R) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  first
  | omega
  | rcases (show a ≤ (0:ℤ) ∨ (1:ℤ) ≤ a by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]

private theorem transportLeaf88 {a h o g g1 P wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ chg) (u4 : 0 ≤ wp) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep - 2 ≤ k) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - 1 - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  first
  | omega
  | rcases (show h ≤ (-1:ℤ) ∨ (0:ℤ) ≤ h by omega) with split0|split0
    · rcases (show yy ≤ (0:ℤ) ∨ (1:ℤ) ≤ yy by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1]
      · rcases (show g ≤ (0:ℤ) ∨ (1:ℤ) ≤ g by omega) with split2|split2
        · rcases (show ep ≤ (-1:ℤ) ∨ (0:ℤ) ≤ ep by omega) with split3|split3
          · rcases (show g ≤ (-1:ℤ) ∨ (0:ℤ) ≤ g by omega) with split4|split4
            · rcases (show ep ≤ (-3:ℤ) ∨ (-2:ℤ) ≤ ep by omega) with split5|split5
              · rcases (show g ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ g by omega) with split6|split6
                · rcases (show ep ≤ (-5:ℤ) ∨ (-4:ℤ) ≤ ep by omega) with split7|split7
                  · rcases (show g ≤ (-3:ℤ) ∨ (-2:ℤ) ≤ g by omega) with split8|split8
                    · rcases (show ep ≤ (-7:ℤ) ∨ (-6:ℤ) ≤ ep by omega) with split9|split9
                      · rcases (show g ≤ (-4:ℤ) ∨ (-3:ℤ) ≤ g by omega) with split10|split10
                        · rcases (show ep ≤ (-9:ℤ) ∨ (-8:ℤ) ≤ ep by omega) with split11|split11
                          · rcases (show g ≤ (-5:ℤ) ∨ (-4:ℤ) ≤ g by omega) with split12|split12
                            · rcases (show ep ≤ (-11:ℤ) ∨ (-10:ℤ) ≤ ep by omega) with split13|split13
                              · rcases (show g ≤ (-6:ℤ) ∨ (-5:ℤ) ≤ g by omega) with split14|split14
                                · rcases (show ep ≤ (-13:ℤ) ∨ (-12:ℤ) ≤ ep by omega) with split15|split15
                                  · rcases (show g ≤ (-7:ℤ) ∨ (-6:ℤ) ≤ g by omega) with split16|split16
                                    · rcases (show ep ≤ (-15:ℤ) ∨ (-14:ℤ) ≤ ep by omega) with split17|split17
                                      · rcases (show g ≤ (-8:ℤ) ∨ (-7:ℤ) ≤ g by omega) with split18|split18
                                        · rcases (show ep ≤ (-17:ℤ) ∨ (-16:ℤ) ≤ ep by omega) with split19|split19
                                          · rcases (show g ≤ (-9:ℤ) ∨ (-8:ℤ) ≤ g by omega) with split20|split20
                                            · rcases (show ep ≤ (-19:ℤ) ∨ (-18:ℤ) ≤ ep by omega) with split21|split21
                                              · rcases (show g ≤ (-10:ℤ) ∨ (-9:ℤ) ≤ g by omega) with split22|split22
                                                · rcases (show ep ≤ (-21:ℤ) ∨ (-20:ℤ) ≤ ep by omega) with split23|split23
                                                  · rcases (show g ≤ (-11:ℤ) ∨ (-10:ℤ) ≤ g by omega) with split24|split24
                                                    · rcases (show ep ≤ (-23:ℤ) ∨ (-22:ℤ) ≤ ep by omega) with split25|split25
                                                      · rcases (show g ≤ (-12:ℤ) ∨ (-11:ℤ) ≤ g by omega) with split26|split26
                                                        · rcases (show ep ≤ (-25:ℤ) ∨ (-24:ℤ) ≤ ep by omega) with split27|split27
                                                          · rcases (show g ≤ (-13:ℤ) ∨ (-12:ℤ) ≤ g by omega) with split28|split28
                                                            · rcases (show ep ≤ (-27:ℤ) ∨ (-26:ℤ) ≤ ep by omega) with split29|split29
                                                              · rcases (show g ≤ (-14:ℤ) ∨ (-13:ℤ) ≤ g by omega) with split30|split30
                                                                · rcases (show ep ≤ (-29:ℤ) ∨ (-28:ℤ) ≤ ep by omega) with split31|split31
                                                                  · rcases (show g ≤ (-15:ℤ) ∨ (-14:ℤ) ≤ g by omega) with split32|split32
                                                                    · grind
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                  · rcases (show R ≤ (12:ℤ) ∨ (13:ℤ) ≤ R by omega) with split32|split32
                                                                    · grind
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                              · rcases (show R ≤ (11:ℤ) ∨ (12:ℤ) ≤ R by omega) with split30|split30
                                                                · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split31|split31
                                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31]
                                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31]
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                          · rcases (show wp ≤ (0:ℤ) ∨ (1:ℤ) ≤ wp by omega) with split28|split28
                                                            · rcases (show R ≤ (10:ℤ) ∨ (11:ℤ) ≤ R by omega) with split29|split29
                                                              · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split30|split30
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29]
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                      · rcases (show wp ≤ (0:ℤ) ∨ (1:ℤ) ≤ wp by omega) with split26|split26
                                                        · rcases (show R ≤ (9:ℤ) ∨ (10:ℤ) ≤ R by omega) with split27|split27
                                                          · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split28|split28
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27]
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                  · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split24|split24
                                                    · rcases (show R ≤ (8:ℤ) ∨ (9:ℤ) ≤ R by omega) with split25|split25
                                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25]
                                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25]
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                              · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split22|split22
                                                · rcases (show R ≤ (7:ℤ) ∨ (8:ℤ) ≤ R by omega) with split23|split23
                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23]
                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23]
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                          · rcases (show R ≤ (6:ℤ) ∨ (7:ℤ) ≤ R by omega) with split20|split20
                                            · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split21|split21
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21]
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21]
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                      · rcases (show R ≤ (5:ℤ) ∨ (6:ℤ) ≤ R by omega) with split18|split18
                                        · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split19|split19
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                  · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split16|split16
                                    · rcases (show R ≤ (4:ℤ) ∨ (5:ℤ) ≤ R by omega) with split17|split17
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17]
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17]
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                              · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split14|split14
                                · rcases (show R ≤ (3:ℤ) ∨ (4:ℤ) ≤ R by omega) with split15|split15
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                          · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split12|split12
                            · rcases (show R ≤ (2:ℤ) ∨ (3:ℤ) ≤ R by omega) with split13|split13
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                      · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split10|split10
                        · rcases (show R ≤ (1:ℤ) ∨ (2:ℤ) ≤ R by omega) with split11|split11
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                  · rcases (show R ≤ (0:ℤ) ∨ (1:ℤ) ≤ R by omega) with split8|split8
                    · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split9|split9
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6]
              · rcases (show R ≤ (-1:ℤ) ∨ (0:ℤ) ≤ R by omega) with split6|split6
                · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split7|split7
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7]
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7]
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4]
          · rcases (show R ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ R by omega) with split4|split4
            · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split5|split5
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4]
        · rcases (show a ≤ (0:ℤ) ∨ (1:ℤ) ≤ a by omega) with split3|split3
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3]
          · rcases (show wp ≤ (0:ℤ) ∨ (1:ℤ) ≤ wp by omega) with split4|split4
            · rcases (show ep ≤ (1:ℤ) ∨ (2:ℤ) ≤ ep by omega) with split5|split5
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5]
              · rcases (show R ≤ (-3:ℤ) ∨ (-2:ℤ) ≤ R by omega) with split6|split6
                · rcases (show ep ≤ (3:ℤ) ∨ (4:ℤ) ≤ ep by omega) with split7|split7
                  · rcases (show g ≤ (1:ℤ) ∨ (2:ℤ) ≤ g by omega) with split8|split8
                    · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split9|split9
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                  · rcases (show R ≤ (-4:ℤ) ∨ (-3:ℤ) ≤ R by omega) with split8|split8
                    · rcases (show ep ≤ (5:ℤ) ∨ (6:ℤ) ≤ ep by omega) with split9|split9
                      · rcases (show g ≤ (2:ℤ) ∨ (3:ℤ) ≤ g by omega) with split10|split10
                        · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split11|split11
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                      · rcases (show R ≤ (-5:ℤ) ∨ (-4:ℤ) ≤ R by omega) with split10|split10
                        · rcases (show ep ≤ (7:ℤ) ∨ (8:ℤ) ≤ ep by omega) with split11|split11
                          · rcases (show g ≤ (3:ℤ) ∨ (4:ℤ) ≤ g by omega) with split12|split12
                            · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split13|split13
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                          · rcases (show R ≤ (-6:ℤ) ∨ (-5:ℤ) ≤ R by omega) with split12|split12
                            · rcases (show ep ≤ (9:ℤ) ∨ (10:ℤ) ≤ ep by omega) with split13|split13
                              · rcases (show g ≤ (4:ℤ) ∨ (5:ℤ) ≤ g by omega) with split14|split14
                                · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split15|split15
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                              · rcases (show R ≤ (-7:ℤ) ∨ (-6:ℤ) ≤ R by omega) with split14|split14
                                · rcases (show ep ≤ (11:ℤ) ∨ (12:ℤ) ≤ ep by omega) with split15|split15
                                  · rcases (show g ≤ (5:ℤ) ∨ (6:ℤ) ≤ g by omega) with split16|split16
                                    · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split17|split17
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17]
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17]
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                  · rcases (show R ≤ (-8:ℤ) ∨ (-7:ℤ) ≤ R by omega) with split16|split16
                                    · rcases (show ep ≤ (13:ℤ) ∨ (14:ℤ) ≤ ep by omega) with split17|split17
                                      · rcases (show g ≤ (6:ℤ) ∨ (7:ℤ) ≤ g by omega) with split18|split18
                                        · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split19|split19
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                      · rcases (show R ≤ (-9:ℤ) ∨ (-8:ℤ) ≤ R by omega) with split18|split18
                                        · rcases (show ep ≤ (15:ℤ) ∨ (16:ℤ) ≤ ep by omega) with split19|split19
                                          · rcases (show g ≤ (7:ℤ) ∨ (8:ℤ) ≤ g by omega) with split20|split20
                                            · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split21|split21
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21]
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21]
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                          · rcases (show R ≤ (-10:ℤ) ∨ (-9:ℤ) ≤ R by omega) with split20|split20
                                            · rcases (show ep ≤ (17:ℤ) ∨ (18:ℤ) ≤ ep by omega) with split21|split21
                                              · rcases (show g ≤ (8:ℤ) ∨ (9:ℤ) ≤ g by omega) with split22|split22
                                                · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split23|split23
                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23]
                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23]
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                              · rcases (show R ≤ (-11:ℤ) ∨ (-10:ℤ) ≤ R by omega) with split22|split22
                                                · rcases (show ep ≤ (19:ℤ) ∨ (20:ℤ) ≤ ep by omega) with split23|split23
                                                  · rcases (show g ≤ (9:ℤ) ∨ (10:ℤ) ≤ g by omega) with split24|split24
                                                    · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split25|split25
                                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25]
                                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25]
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                  · rcases (show R ≤ (-12:ℤ) ∨ (-11:ℤ) ≤ R by omega) with split24|split24
                                                    · rcases (show ep ≤ (21:ℤ) ∨ (22:ℤ) ≤ ep by omega) with split25|split25
                                                      · rcases (show g ≤ (10:ℤ) ∨ (11:ℤ) ≤ g by omega) with split26|split26
                                                        · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split27|split27
                                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27]
                                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27]
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                      · rcases (show R ≤ (-13:ℤ) ∨ (-12:ℤ) ≤ R by omega) with split26|split26
                                                        · rcases (show ep ≤ (23:ℤ) ∨ (24:ℤ) ≤ ep by omega) with split27|split27
                                                          · rcases (show g ≤ (11:ℤ) ∨ (12:ℤ) ≤ g by omega) with split28|split28
                                                            · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split29|split29
                                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29]
                                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29]
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                          · rcases (show R ≤ (-14:ℤ) ∨ (-13:ℤ) ≤ R by omega) with split28|split28
                                                            · rcases (show ep ≤ (25:ℤ) ∨ (26:ℤ) ≤ ep by omega) with split29|split29
                                                              · rcases (show g ≤ (12:ℤ) ∨ (13:ℤ) ≤ g by omega) with split30|split30
                                                                · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split31|split31
                                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31]
                                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31]
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                              · rcases (show R ≤ (-15:ℤ) ∨ (-14:ℤ) ≤ R by omega) with split30|split30
                                                                · rcases (show ep ≤ (27:ℤ) ∨ (28:ℤ) ≤ ep by omega) with split31|split31
                                                                  · rcases (show g ≤ (13:ℤ) ∨ (14:ℤ) ≤ g by omega) with split32|split32
                                                                    · grind
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                  · rcases (show R ≤ (-16:ℤ) ∨ (-15:ℤ) ≤ R by omega) with split32|split32
                                                                    · grind
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0]

private theorem transportLeaf89 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ m) (u3 : 0 ≤ zd) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : g + zd ≤ wp) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th = o + 2 * g) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf90 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u4 : 2 * ep - 2 ≤ k) (u5 : P = e2 + 2 * wp) (u6 : ep ≤ th - m) (u7 : fw = wp + (R - g1)) (u8 : g + zd ≤ wp) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th + 2) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th = o + 2 * g) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf91 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ zd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep - 2 ≤ k) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf92 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ m) (u3 : 0 ≤ zd) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * m ≤ th) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2) (u11 : o = 2 * e2 + zz) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  first
  | omega
  | rcases (show x ≤ (-1:ℤ) ∨ (0:ℤ) ≤ x by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0]

private theorem transportLeaf93 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u4 : 2 * ep - 2 ≤ k) (u5 : P = e2 + 2 * wp) (u6 : ep ≤ th - m) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th + 2) (u10 : o = 2 * e2 + zz) (u11 : th = o + 2 * g) (u12 : th ≤ 2 * m) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  first
  | omega
  | rcases (show x ≤ (-1:ℤ) ∨ (0:ℤ) ≤ x by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0]

private theorem transportLeaf94 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc pb chg H az : ℤ} (u0 : -10 ≤ a + zz + 4 * sc) (u1 : 0 ≤ a) (u2 : 0 ≤ chg) (u3 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u4 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u5 : H = 16) (u6 : P = e2 + 2 * wp) (u7 : Vv = kr - 2 * x) (u8 : fw = wp + (R - g1)) (u9 : g - 1 - R - pb ≤ P) (u10 : g1 = H) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : sc = k + R - g1) (u18 : th - m - 1 - a = 2 * R) (u19 : th = o + 2 * g) (u20 : x = e2 + wp) (u21 : zd = 0) (u22 : zz = 1) : False := by
  first
  | omega
  | rcases (show R ≤ (-4:ℤ) ∨ (-3:ℤ) ≤ R by omega) with split0|split0
    · rcases (show x ≤ (4:ℤ) ∨ (5:ℤ) ≤ x by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1]
      · rcases (show az ≤ (5:ℤ) ∨ (6:ℤ) ≤ az by omega) with split2|split2
        · rcases (show Vv ≤ (-1:ℤ) ∨ (0:ℤ) ≤ Vv by omega) with split3|split3
          · rcases (show sc ≤ (-3:ℤ) ∨ (-2:ℤ) ≤ sc by omega) with split4|split4
            · rcases (show sc ≤ (-4:ℤ) ∨ (-3:ℤ) ≤ sc by omega) with split5|split5
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5]
              · rcases (show Vv ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ Vv by omega) with split6|split6
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6]
                · rcases (show chg ≤ (1:ℤ) ∨ (2:ℤ) ≤ chg by omega) with split7|split7
                  · rcases (show x ≤ (5:ℤ) ∨ (6:ℤ) ≤ x by omega) with split8|split8
                    · rcases (show az ≤ (4:ℤ) ∨ (5:ℤ) ≤ az by omega) with split9|split9
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0]

private theorem transportLeaf95 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ a) (u4 : 0 ≤ chg) (u5 : 0 ≤ zd) (u6 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u7 : 2 * pb - (th - ep - h - 1) = 0) (u8 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u9 : H = 16) (u10 : P = e2 + 2 * wp) (u11 : Vv = kr - 2 * x) (u12 : fw = wp + (R - g1)) (u13 : g - 1 - R - pb ≤ P) (u14 : g1 = H) (u15 : k = 2 * kr) (u16 : loss = -(o + 2 * fw)) (u17 : loss ≤ 2 * m - th + 2) (u18 : o = 2 * e2 + zz) (u19 : sc = k + R - g1) (u20 : th - m - 1 - a = 2 * R) (u21 : th = o + 2 * g) (u22 : wp = g + zd) (u23 : x = e2 + wp) (u24 : zz = 1) : False := by
  first
  | omega
  | rcases (show pb ≤ (0:ℤ) ∨ (1:ℤ) ≤ pb by omega) with split0|split0
    · rcases (show Vv ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ Vv by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1]
      · rcases (show az ≤ (4:ℤ) ∨ (5:ℤ) ≤ az by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2]
        · rcases (show kr ≤ (9:ℤ) ∨ (10:ℤ) ≤ kr by omega) with split3|split3
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3]
          · rcases (show az ≤ (5:ℤ) ∨ (6:ℤ) ≤ az by omega) with split4|split4
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4]
            · rcases (show kr ≤ (10:ℤ) ∨ (11:ℤ) ≤ kr by omega) with split5|split5
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5]
              · rcases (show Vv ≤ (0:ℤ) ∨ (1:ℤ) ≤ Vv by omega) with split6|split6
                · rcases (show sc ≤ (-3:ℤ) ∨ (-2:ℤ) ≤ sc by omega) with split7|split7
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7]
                  · rcases (show Vv ≤ (-1:ℤ) ∨ (0:ℤ) ≤ Vv by omega) with split8|split8
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                    · rcases (show sc ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ sc by omega) with split9|split9
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                      · rcases (show az ≤ (7:ℤ) ∨ (8:ℤ) ≤ az by omega) with split10|split10
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                · rcases (show pb ≤ (-3:ℤ) ∨ (-2:ℤ) ≤ pb by omega) with split7|split7
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7]
                  · rcases (show x ≤ (5:ℤ) ∨ (6:ℤ) ≤ x by omega) with split8|split8
                    · rcases (show zd ≤ (1:ℤ) ∨ (2:ℤ) ≤ zd by omega) with split9|split9
                      · rcases (show ep ≤ (10:ℤ) ∨ (11:ℤ) ≤ ep by omega) with split10|split10
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]

private theorem transportLeaf96 {h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ chg) (u3 : 0 ≤ th - ep - h - 1) (u4 : 0 ≤ zd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep - 2 ≤ k) (u7 : 2 * pb - (th - ep - h - 1) = 1) (u8 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u9 : H = 16) (u10 : P = e2 + 2 * wp) (u11 : Vv = kr - 2 * x) (u12 : fw = wp + (R - g1)) (u13 : g - 1 - R - pb ≤ P) (u14 : g1 = H) (u15 : k = 2 * kr) (u16 : loss = -(o + 2 * fw)) (u17 : loss ≤ 2 * m - th + 2) (u18 : o = 2 * e2 + zz) (u19 : sc = k + R - g1) (u20 : th = o + 2 * g) (u21 : wp = g + zd) (u22 : x = e2 + wp) (u23 : zz = 1) : False := by
  first
  | omega
  | rcases (show pb ≤ (0:ℤ) ∨ (1:ℤ) ≤ pb by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0]
    · rcases (show az ≤ (3:ℤ) ∨ (4:ℤ) ≤ az by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1]
      · rcases (show x ≤ (4:ℤ) ∨ (5:ℤ) ≤ x by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2]
        · rcases (show zd ≤ (0:ℤ) ∨ (1:ℤ) ≤ zd by omega) with split3|split3
          · rcases (show Vv ≤ (-1:ℤ) ∨ (0:ℤ) ≤ Vv by omega) with split4|split4
            · rcases (show az ≤ (5:ℤ) ∨ (6:ℤ) ≤ az by omega) with split5|split5
              · rcases (show sc ≤ (-3:ℤ) ∨ (-2:ℤ) ≤ sc by omega) with split6|split6
                · rcases (show x ≤ (5:ℤ) ∨ (6:ℤ) ≤ x by omega) with split7|split7
                  · rcases (show az ≤ (4:ℤ) ∨ (5:ℤ) ≤ az by omega) with split8|split8
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3, split4, split5, split6, split7]
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3, split4, split5, split6]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3, split4, split5]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3, split4]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3]

private theorem transportLeaf97 {a h o g1 yd P wp m yy zz e2 k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ chg) (u4 : 0 ≤ m) (u5 : 0 ≤ yd) (u6 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u7 : 2 * ep - 2 ≤ k) (u8 : H = 16) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf98 {a h o g1 yd P wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep - 2 ≤ k) (u7 : H = 16) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf99 {a h o g1 yd P wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep - 2 ≤ k) (u7 : H = 16) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th - m - 1 - a = 2 * R) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf100 {a h o g g1 yd zd P wp yy zz e2 k loss R fw x sc chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : -10 ≤ a + zz + 4 * sc) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u6 : H = 16) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf101 {a h o g g1 yd zd P wp m yy zz e2 th k loss R fw x sc ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : -10 ≤ a + zz + 4 * sc) (u3 : 0 ≤ 2 * ep - m) (u4 : 0 ≤ chg) (u5 : 0 ≤ yd) (u6 : 0 ≤ zd) (u7 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u8 : H = 16) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : ep ≤ th - m) (u12 : fw = wp + (R - g1)) (u13 : g + zd = g1 + yd) (u14 : g + zd ≤ wp) (u15 : g1 = H) (u16 : loss = -(o + 2 * fw)) (u17 : loss ≤ 2 * m - th + 2) (u18 : o = 2 * e2 + zz) (u19 : sc = k + R - g1) (u20 : th = o + 2 * g) (u21 : x = e2 + wp) (u22 : yy ≤ 1) (u23 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23]

private theorem transportLeaf102 {a h o g g1 yd zd P wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep - 2 ≤ k) (u7 : H = 16) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf103 {a h o g1 P wp yy zz e2 k loss R fw x sc chg H : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : H = 16) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf104 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x sc ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : -10 ≤ a + zz + 4 * sc) (u3 : 0 ≤ 2 * ep - m) (u4 : 0 ≤ P) (u5 : 0 ≤ zd) (u6 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u7 : 2 * H ≤ g1) (u8 : H = 16) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : ep ≤ th - m) (u12 : fw = wp + (R - g1)) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th + 2) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th = o + 2 * g) (u19 : wp = g + zd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf105 {a o g g1 zd P wp m zz e2 th k loss R fw x sc pb chg H : ℤ} (u0 : -10 ≤ a + zz + 4 * sc) (u1 : 0 ≤ zd) (u2 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u3 : 2 * H ≤ g1) (u4 : H = 16) (u5 : P = e2 + 2 * wp) (u6 : fw = wp + (R - g1)) (u7 : g - 1 - R - pb ≤ P) (u8 : g1 - H ≤ chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th + 2) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : pb = 0) (u14 : sc = k + R - g1) (u15 : th - m - 1 - a = 2 * R) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf106 {a h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ zd) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * pb - (th - ep - h - 1) = 0) (u7 : H = 16) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 - H ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g + zd) (u20 : x = e2 + wp) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf107 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ zd) (u3 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u4 : 2 * H ≤ g1) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 1) (u7 : H = 16) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 - H ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf108 {a h o g1 yd P wp yy zz e2 k loss R fw x sc chg H : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ a) (u3 : 0 ≤ yd) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : H = 16) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf109 {a h o g1 yd P wp m yy zz e2 th k loss R fw x sc ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : -10 ≤ a + zz + 4 * sc) (u3 : 0 ≤ 2 * ep - m) (u4 : 0 ≤ yd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * H ≤ g1) (u7 : H = 16) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : ep - 1 ≤ a + 2 * R) (u11 : ep ≤ th - m) (u12 : fw = wp + (R - g1)) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th + 2) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf110 {a h o g1 yd P wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : H = 16) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g1 - H ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th - m - 1 - a = 2 * R) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf111 {a h o g1 P wp yy zz e2 k loss R fw x sc chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : -10 ≤ a + zz + 4 * sc) (u3 : 0 ≤ P) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : H = 16) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf112 {o g1 P wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u4 : 2 * H ≤ g1) (u5 : 2 * ep - 2 ≤ k) (u6 : H = 16) (u7 : P = e2 + 2 * wp) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th + 2) (u13 : o = 2 * e2 + zz) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf113 {a h o g g1 yd zd P wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * H ≤ g1) (u7 : 2 * ep - 2 ≤ k) (u8 : H = 16) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g + zd = g1 + yd) (u13 : g + zd ≤ wp) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf114 {o g1 P wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ chg) (u4 : 0 ≤ m) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep - 2 ≤ k) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2) (u11 : o = 2 * e2 + zz) (u12 : x = e2 + wp) (u13 : zz = 0) : False := by
  first
  | omega
  | rcases (show wp ≤ (0:ℤ) ∨ (1:ℤ) ≤ wp by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0]

private theorem transportLeaf115 {a h o g1 P wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ chg) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : ep - 1 ≤ a + 2 * R) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : o = 2 * e2 + zz) (u15 : th ≤ 2 * m) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  first
  | omega
  | rcases (show a ≤ (0:ℤ) ∨ (1:ℤ) ≤ a by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0]

private theorem transportLeaf116 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep - 2 ≤ k) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - 1 - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  first
  | omega
  | rcases (show h ≤ (-1:ℤ) ∨ (0:ℤ) ≤ h by omega) with split0|split0
    · rcases (show yy ≤ (0:ℤ) ∨ (1:ℤ) ≤ yy by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1]
      · rcases (show g ≤ (0:ℤ) ∨ (1:ℤ) ≤ g by omega) with split2|split2
        · rcases (show ep ≤ (-1:ℤ) ∨ (0:ℤ) ≤ ep by omega) with split3|split3
          · rcases (show g ≤ (-1:ℤ) ∨ (0:ℤ) ≤ g by omega) with split4|split4
            · rcases (show ep ≤ (-3:ℤ) ∨ (-2:ℤ) ≤ ep by omega) with split5|split5
              · rcases (show g ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ g by omega) with split6|split6
                · rcases (show ep ≤ (-5:ℤ) ∨ (-4:ℤ) ≤ ep by omega) with split7|split7
                  · rcases (show g ≤ (-3:ℤ) ∨ (-2:ℤ) ≤ g by omega) with split8|split8
                    · rcases (show ep ≤ (-7:ℤ) ∨ (-6:ℤ) ≤ ep by omega) with split9|split9
                      · rcases (show g ≤ (-4:ℤ) ∨ (-3:ℤ) ≤ g by omega) with split10|split10
                        · rcases (show ep ≤ (-9:ℤ) ∨ (-8:ℤ) ≤ ep by omega) with split11|split11
                          · rcases (show g ≤ (-5:ℤ) ∨ (-4:ℤ) ≤ g by omega) with split12|split12
                            · rcases (show ep ≤ (-11:ℤ) ∨ (-10:ℤ) ≤ ep by omega) with split13|split13
                              · rcases (show g ≤ (-6:ℤ) ∨ (-5:ℤ) ≤ g by omega) with split14|split14
                                · rcases (show ep ≤ (-13:ℤ) ∨ (-12:ℤ) ≤ ep by omega) with split15|split15
                                  · rcases (show g ≤ (-7:ℤ) ∨ (-6:ℤ) ≤ g by omega) with split16|split16
                                    · rcases (show ep ≤ (-15:ℤ) ∨ (-14:ℤ) ≤ ep by omega) with split17|split17
                                      · rcases (show g ≤ (-8:ℤ) ∨ (-7:ℤ) ≤ g by omega) with split18|split18
                                        · rcases (show ep ≤ (-17:ℤ) ∨ (-16:ℤ) ≤ ep by omega) with split19|split19
                                          · rcases (show g ≤ (-9:ℤ) ∨ (-8:ℤ) ≤ g by omega) with split20|split20
                                            · rcases (show ep ≤ (-19:ℤ) ∨ (-18:ℤ) ≤ ep by omega) with split21|split21
                                              · rcases (show g ≤ (-10:ℤ) ∨ (-9:ℤ) ≤ g by omega) with split22|split22
                                                · rcases (show ep ≤ (-21:ℤ) ∨ (-20:ℤ) ≤ ep by omega) with split23|split23
                                                  · rcases (show g ≤ (-11:ℤ) ∨ (-10:ℤ) ≤ g by omega) with split24|split24
                                                    · rcases (show ep ≤ (-23:ℤ) ∨ (-22:ℤ) ≤ ep by omega) with split25|split25
                                                      · rcases (show g ≤ (-12:ℤ) ∨ (-11:ℤ) ≤ g by omega) with split26|split26
                                                        · rcases (show ep ≤ (-25:ℤ) ∨ (-24:ℤ) ≤ ep by omega) with split27|split27
                                                          · rcases (show g ≤ (-13:ℤ) ∨ (-12:ℤ) ≤ g by omega) with split28|split28
                                                            · rcases (show ep ≤ (-27:ℤ) ∨ (-26:ℤ) ≤ ep by omega) with split29|split29
                                                              · rcases (show g ≤ (-14:ℤ) ∨ (-13:ℤ) ≤ g by omega) with split30|split30
                                                                · rcases (show ep ≤ (-29:ℤ) ∨ (-28:ℤ) ≤ ep by omega) with split31|split31
                                                                  · rcases (show g ≤ (-15:ℤ) ∨ (-14:ℤ) ≤ g by omega) with split32|split32
                                                                    · grind
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                  · rcases (show R ≤ (12:ℤ) ∨ (13:ℤ) ≤ R by omega) with split32|split32
                                                                    · grind
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                              · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split30|split30
                                                                · rcases (show R ≤ (11:ℤ) ∨ (12:ℤ) ≤ R by omega) with split31|split31
                                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31]
                                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31]
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                          · rcases (show R ≤ (10:ℤ) ∨ (11:ℤ) ≤ R by omega) with split28|split28
                                                            · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split29|split29
                                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29]
                                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29]
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                      · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split26|split26
                                                        · rcases (show R ≤ (9:ℤ) ∨ (10:ℤ) ≤ R by omega) with split27|split27
                                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27]
                                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27]
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                  · rcases (show R ≤ (8:ℤ) ∨ (9:ℤ) ≤ R by omega) with split24|split24
                                                    · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split25|split25
                                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25]
                                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25]
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                              · rcases (show wp ≤ (0:ℤ) ∨ (1:ℤ) ≤ wp by omega) with split22|split22
                                                · rcases (show R ≤ (7:ℤ) ∨ (8:ℤ) ≤ R by omega) with split23|split23
                                                  · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split24|split24
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23]
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                          · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split20|split20
                                            · rcases (show R ≤ (6:ℤ) ∨ (7:ℤ) ≤ R by omega) with split21|split21
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21]
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21]
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                      · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split18|split18
                                        · rcases (show R ≤ (5:ℤ) ∨ (6:ℤ) ≤ R by omega) with split19|split19
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                  · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split16|split16
                                    · rcases (show R ≤ (4:ℤ) ∨ (5:ℤ) ≤ R by omega) with split17|split17
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17]
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17]
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                              · rcases (show R ≤ (3:ℤ) ∨ (4:ℤ) ≤ R by omega) with split14|split14
                                · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split15|split15
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                          · rcases (show R ≤ (2:ℤ) ∨ (3:ℤ) ≤ R by omega) with split12|split12
                            · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split13|split13
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                      · rcases (show R ≤ (1:ℤ) ∨ (2:ℤ) ≤ R by omega) with split10|split10
                        · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split11|split11
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                  · rcases (show R ≤ (0:ℤ) ∨ (1:ℤ) ≤ R by omega) with split8|split8
                    · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split9|split9
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6]
              · rcases (show R ≤ (-1:ℤ) ∨ (0:ℤ) ≤ R by omega) with split6|split6
                · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split7|split7
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7]
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7]
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4]
          · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split4|split4
            · rcases (show R ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ R by omega) with split5|split5
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4]
        · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split3|split3
          · rcases (show g ≤ (1:ℤ) ∨ (2:ℤ) ≤ g by omega) with split4|split4
            · rcases (show R ≤ (-3:ℤ) ∨ (-2:ℤ) ≤ R by omega) with split5|split5
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5]
              · rcases (show ep ≤ (1:ℤ) ∨ (2:ℤ) ≤ ep by omega) with split6|split6
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6]
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6]
            · rcases (show a ≤ (0:ℤ) ∨ (1:ℤ) ≤ a by omega) with split5|split5
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5]
              · rcases (show wp ≤ (0:ℤ) ∨ (1:ℤ) ≤ wp by omega) with split6|split6
                · rcases (show ep ≤ (3:ℤ) ∨ (4:ℤ) ≤ ep by omega) with split7|split7
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7]
                  · rcases (show R ≤ (-4:ℤ) ∨ (-3:ℤ) ≤ R by omega) with split8|split8
                    · rcases (show ep ≤ (5:ℤ) ∨ (6:ℤ) ≤ ep by omega) with split9|split9
                      · rcases (show g ≤ (2:ℤ) ∨ (3:ℤ) ≤ g by omega) with split10|split10
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                      · rcases (show R ≤ (-5:ℤ) ∨ (-4:ℤ) ≤ R by omega) with split10|split10
                        · rcases (show g ≤ (3:ℤ) ∨ (4:ℤ) ≤ g by omega) with split11|split11
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                          · rcases (show ep ≤ (7:ℤ) ∨ (8:ℤ) ≤ ep by omega) with split12|split12
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                            · rcases (show R ≤ (-6:ℤ) ∨ (-5:ℤ) ≤ R by omega) with split13|split13
                              · rcases (show ep ≤ (9:ℤ) ∨ (10:ℤ) ≤ ep by omega) with split14|split14
                                · rcases (show g ≤ (4:ℤ) ∨ (5:ℤ) ≤ g by omega) with split15|split15
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                                · rcases (show R ≤ (-7:ℤ) ∨ (-6:ℤ) ≤ R by omega) with split15|split15
                                  · rcases (show g ≤ (5:ℤ) ∨ (6:ℤ) ≤ g by omega) with split16|split16
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                    · rcases (show ep ≤ (11:ℤ) ∨ (12:ℤ) ≤ ep by omega) with split17|split17
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17]
                                      · rcases (show R ≤ (-8:ℤ) ∨ (-7:ℤ) ≤ R by omega) with split18|split18
                                        · rcases (show ep ≤ (13:ℤ) ∨ (14:ℤ) ≤ ep by omega) with split19|split19
                                          · rcases (show g ≤ (6:ℤ) ∨ (7:ℤ) ≤ g by omega) with split20|split20
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                          · rcases (show R ≤ (-9:ℤ) ∨ (-8:ℤ) ≤ R by omega) with split20|split20
                                            · rcases (show g ≤ (7:ℤ) ∨ (8:ℤ) ≤ g by omega) with split21|split21
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21]
                                              · rcases (show ep ≤ (15:ℤ) ∨ (16:ℤ) ≤ ep by omega) with split22|split22
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                                · rcases (show R ≤ (-10:ℤ) ∨ (-9:ℤ) ≤ R by omega) with split23|split23
                                                  · rcases (show g ≤ (8:ℤ) ∨ (9:ℤ) ≤ g by omega) with split24|split24
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                    · rcases (show R ≤ (-11:ℤ) ∨ (-10:ℤ) ≤ R by omega) with split25|split25
                                                      · rcases (show g ≤ (9:ℤ) ∨ (10:ℤ) ≤ g by omega) with split26|split26
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                        · rcases (show R ≤ (-12:ℤ) ∨ (-11:ℤ) ≤ R by omega) with split27|split27
                                                          · rcases (show g ≤ (10:ℤ) ∨ (11:ℤ) ≤ g by omega) with split28|split28
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                            · rcases (show R ≤ (-13:ℤ) ∨ (-12:ℤ) ≤ R by omega) with split29|split29
                                                              · rcases (show g ≤ (11:ℤ) ∨ (12:ℤ) ≤ g by omega) with split30|split30
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                                · rcases (show R ≤ (-14:ℤ) ∨ (-13:ℤ) ≤ R by omega) with split31|split31
                                                                  · rcases (show g ≤ (12:ℤ) ∨ (13:ℤ) ≤ g by omega) with split32|split32
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                    · grind
                                                                  · rcases (show ep ≤ (23:ℤ) ∨ (24:ℤ) ≤ ep by omega) with split32|split32
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                              · rcases (show ep ≤ (21:ℤ) ∨ (22:ℤ) ≤ ep by omega) with split30|split30
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                          · rcases (show ep ≤ (19:ℤ) ∨ (20:ℤ) ≤ ep by omega) with split28|split28
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                      · rcases (show ep ≤ (17:ℤ) ∨ (18:ℤ) ≤ ep by omega) with split26|split26
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23]
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]

private theorem transportLeaf117 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : -1 ≤ h) (u1 : -11 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ g) (u5 : 0 ≤ zd) (u6 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th + 2) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : th ≤ 2 * m) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  first
  | omega
  | rcases (show x ≤ (-1:ℤ) ∨ (0:ℤ) ≤ x by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0]

private theorem transportLeaf118 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 0 ≤ chg) (u3 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u4 : 2 * ep - 2 ≤ k) (u5 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u6 : H = 16) (u7 : P = e2 + 2 * wp) (u8 : Vv = kr - 2 * x) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 = H) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : sc = k + R - g1) (u18 : th - m - 1 - a = 2 * R) (u19 : th = o + 2 * g) (u20 : wp = g + zd) (u21 : x = e2 + wp) (u22 : zd = 0) (u23 : zz = 1) : False := by
  first
  | omega
  | rcases (show Vv ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ Vv by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0]
    · rcases (show x ≤ (5:ℤ) ∨ (6:ℤ) ≤ x by omega) with split1|split1
      · rcases (show Vv ≤ (3:ℤ) ∨ (4:ℤ) ≤ Vv by omega) with split2|split2
        · rcases (show x ≤ (4:ℤ) ∨ (5:ℤ) ≤ x by omega) with split3|split3
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3]
          · rcases (show Vv ≤ (1:ℤ) ∨ (2:ℤ) ≤ Vv by omega) with split4|split4
            · rcases (show az ≤ (5:ℤ) ∨ (6:ℤ) ≤ az by omega) with split5|split5
              · rcases (show a ≤ (0:ℤ) ∨ (1:ℤ) ≤ a by omega) with split6|split6
                · rcases (show Vv ≤ (-1:ℤ) ∨ (0:ℤ) ≤ Vv by omega) with split7|split7
                  · rcases (show az ≤ (4:ℤ) ∨ (5:ℤ) ≤ az by omega) with split8|split8
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3, split4, split5, split6, split7]
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3, split4, split5, split6]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3, split4, split5]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3, split4]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1]

private theorem transportLeaf119 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ chg) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 0) (u7 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u8 : H = 16) (u9 : P = e2 + 2 * wp) (u10 : Vv = kr - 2 * x) (u11 : fw = wp + (R - g1)) (u12 : g - 1 - R - pb ≤ P) (u13 : g1 = H) (u14 : k = 2 * kr) (u15 : loss = -(o + 2 * fw)) (u16 : loss ≤ 2 * m - th + 2) (u17 : o = 2 * e2 + zz) (u18 : sc = k + R - g1) (u19 : th - m - 1 - a = 2 * R) (u20 : th = o + 2 * g) (u21 : wp = g + zd) (u22 : x = e2 + wp) (u23 : zd = 0) (u24 : zz = 1) : False := by
  first
  | omega
  | rcases (show x ≤ (4:ℤ) ∨ (5:ℤ) ≤ x by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]
    · rcases (show Vv ≤ (1:ℤ) ∨ (2:ℤ) ≤ Vv by omega) with split1|split1
      · rcases (show pb ≤ (0:ℤ) ∨ (1:ℤ) ≤ pb by omega) with split2|split2
        · rcases (show az ≤ (5:ℤ) ∨ (6:ℤ) ≤ az by omega) with split3|split3
          · rcases (show Vv ≤ (-1:ℤ) ∨ (0:ℤ) ≤ Vv by omega) with split4|split4
            · rcases (show Vv ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ Vv by omega) with split5|split5
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5]
              · rcases (show a ≤ (1:ℤ) ∨ (2:ℤ) ≤ a by omega) with split6|split6
                · rcases (show az ≤ (4:ℤ) ∨ (5:ℤ) ≤ az by omega) with split7|split7
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7]
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7]
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1]

private theorem transportLeaf120 {a h o g1 yd P wp yy zz e2 k loss R fw x sc chg H : ℤ} (u0 : -1 ≤ h) (u1 : -11 ≤ a + zz + 4 * sc) (u2 : 0 ≤ a) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u6 : H = 16) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g1 = H) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf121 {a h o g1 yd P wp m yy zz e2 k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ chg) (u4 : 0 ≤ m) (u5 : 0 ≤ yd) (u6 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u7 : 2 * ep - 2 ≤ k) (u8 : H = 16) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : ep - 1 ≤ a + 2 * R) (u12 : fw = wp + (R - g1)) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf122 {a h o g g1 yd zd P wp yy zz e2 k loss R fw x sc chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : -11 ≤ a + zz + 4 * sc) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u6 : H = 16) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf123 {o g g1 yd zd P wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ chg) (u3 : 0 ≤ yd) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : H = 16) (u7 : P = e2 + 2 * wp) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf124 {a h o g1 P wp yy zz e2 k loss R fw x sc chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : -11 ≤ a + zz + 4 * sc) (u3 : 0 ≤ P) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : H = 16) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf125 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x sc ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : -11 ≤ a + zz + 4 * sc) (u3 : 0 ≤ 2 * ep - m) (u4 : 0 ≤ P) (u5 : 0 ≤ zd) (u6 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u7 : 2 * H ≤ g1) (u8 : H = 16) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : ep ≤ th - m) (u12 : fw = wp + (R - g1)) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th + 2) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th = o + 2 * g) (u19 : wp = g + zd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf126 {o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u3 : 2 * H ≤ g1) (u4 : 2 * ep - 2 ≤ k) (u5 : H = 16) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : g - 1 - R - pb ≤ P) (u9 : g1 - H ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th + 2) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf127 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ zd) (u3 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u4 : 2 * H ≤ g1) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 0) (u7 : H = 16) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 - H ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf128 {a h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u4 : 2 * H ≤ g1) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 1) (u7 : H = 16) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 - H ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : o = 2 * e2 + zz) (u15 : th - m - 1 - a = 2 * R) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zd = 0) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf129 {a h o g1 yd P wp yy zz e2 k loss R fw x sc chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : -11 ≤ a + zz + 4 * sc) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * H ≤ g1) (u7 : H = 16) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf130 {a h o g1 yd P wp m yy zz e2 th k loss R fw x sc ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : -11 ≤ a + zz + 4 * sc) (u3 : 0 ≤ 2 * ep - m) (u4 : 0 ≤ chg) (u5 : 0 ≤ yd) (u6 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u7 : 2 * H ≤ g1) (u8 : H = 16) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : ep - 1 ≤ a + 2 * R) (u12 : ep ≤ th - m) (u13 : fw = wp + (R - g1)) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th + 2) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf131 {a h o g1 P wp yy zz e2 k loss R fw x sc chg H : ℤ} (u0 : -1 ≤ h) (u1 : -11 ≤ a + zz + 4 * sc) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : H = 16) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf132 {o g g1 yd zd P wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ yd) (u3 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u4 : 2 * H ≤ g1) (u5 : 2 * ep - 2 ≤ k) (u6 : H = 16) (u7 : P = e2 + 2 * wp) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf133 {a h o g g1 yd zd P wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : H = 16) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem lossIFour6416_exterior_int
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (chg H az : ℤ) (hH : H = 16) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 0 ∧ zz = 1) ∨ (g1 = H ∧ zd = 0 ∧ zz = 0) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 0)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    24 * (g1 - R) ≤ 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) := by
  by_contra! bad
  have badI : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩ | ⟨hg1c3x0,hg1c3x1,hg1c3x2⟩
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf0 hep0 hchg hg hm ho hzd badI hdl hcf hpeq hloss hsc0x1 hsf hcr0x0 hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf1 hep0 hchg hg ho hzd badI hdl hcf hpe0x0 hpeq hloss hsc1x1 hsf hcr0x0 hDeq hg1c0x1
        · exact transportLeaf2 hep0 hchg hg hh hzd badI hdl hcf hff hpeq hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf3 hep0 hP hchg hm ho badI hdl hcf hpeq hloss hsc0x1 hsf hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf4 hep0 hP hchg ho badI hdl hcf hpe0x0 hpeq hloss hsc1x1 hsf hDeq hg1c0x1
        · exact transportLeaf5 hep0 hchg hh ho hyd badI hdl hcf hff hpeq hg1c0x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf3 hep0 hP hchg hm ho badI hdl hcf hpeq hloss hsc0x1 hsf hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf4 hep0 hP hchg ho badI hdl hcf hpe0x0 hpeq hloss hsc1x1 hsf hDeq hg1c0x1
        · exact transportLeaf6 hep0 hchg hh hwp hzd badI hdl hcf hff hpeq hcr2x1 hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf7 hep0 hP hchg hm ho badI hdl hcf hpeq hloss hsc0x1 hsf hDeq hg1c1x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf8 hep0 hP hchg ho badI hdl hcf hpe0x0 hpeq hloss hsc1x1 hsf hDeq hg1c1x1
        · exact transportLeaf9 hep0 hchg hh hwp hzd badI hdl hratio hcf hVeq hff hpeq hg1c1x0 hdeq hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c1x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf7 hep0 hP hchg hm ho badI hdl hcf hpeq hloss hsc0x1 hsf hDeq hg1c1x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf8 hep0 hP hchg ho badI hdl hcf hpe0x0 hpeq hloss hsc1x1 hsf hDeq hg1c1x1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf10 hep0 hP hchg hg hm ho badI hdl hcf hpeq hmp hg1c1x0 hloss hsf hpb0x1 hDeq hg1c1x1
          · exact transportLeaf11 hep0 hP hchg hh ho hpb1x0 badI hdl hpb1x1 hcf hpeq hmp hg1c1x0 hloss hsc1x1 hsf hwr hDeq hg1c1x1
          · exact transportLeaf12 hep0 hP hchg hh ho hpb2x0 badI hdl hpb2x1 hcf hpeq hmp hg1c1x0 hloss hsc1x1 hsf hwr hDeq hg1c1x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf7 hep0 hP hchg hm ho badI hdl hcf hpeq hloss hsc0x1 hsf hDeq hg1c1x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf8 hep0 hP hchg ho badI hdl hcf hpe0x0 hpeq hloss hsc1x1 hsf hDeq hg1c1x1
        · exact transportLeaf13 hep0 hchg hg hh hzd badI hdl hratio hcf hVeq hff hpeq hcr2x1 hg1c1x0 hdeq hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c1x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf0 hep0 hchg hg hm ho hzd badI hdl hcf hpeq hloss hsc0x1 hsf hcr0x0 hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf1 hep0 hchg hg ho hzd badI hdl hcf hpe0x0 hpeq hloss hsc1x1 hsf hcr0x0 hDeq hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf14 hep0 ha hchg badI hdl hH hcf hpeq hmp hg1c2x0 hloss hsc1x1 hsf hpb0x1 hpe1x0 hwr hcr0x0 hDeq hg1c2x1 hg1c2x2
          · exact transportLeaf15 hep0 ha hchg hh hpb1x0 hzd badI hdl hpb1x1 hH hcf hpeq hmp hg1c2x0 hloss hsc1x1 hsf hpe1x0 hwr hcr0x0 hDeq hg1c2x2
          · exact transportLeaf16 hep0 hchg hh hpb2x0 hzd badI hdl hpb2x1 hH hcf hpeq hmp hg1c2x0 hloss hsc1x1 hsf hwr hcr0x0 hDeq hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf3 hep0 hP hchg hm ho badI hdl hcf hpeq hloss hsc0x1 hsf hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf17 hep0 hchg hg1_0 ho hyd badI hdl hcf hpe0x0 hpeq hloss hsc1x1 hsf hcr1x0 hDeq hg1c2x2
        · exact transportLeaf18 hep0 hchg hh ho hyd badI hdl hH hcf hff hpeq hg1c2x0 hloss hmcap hsf hpe1x0 hcr1x0 hDeq hyy1 hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf3 hep0 hP hchg hm ho badI hdl hcf hpeq hloss hsc0x1 hsf hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf19 hep0 hchg hg ho hzd badI hdl hcf hpe0x0 hpeq hcr2x1 hloss hsc1x1 hsf hDeq hg1c2x2
        · exact transportLeaf20 hep0 hchg hh ho hyd badI hdl hH hcf hff hpeq hcr2x0 hcr2x1 hg1c2x0 hloss hmcap hsf hpe1x0 hDeq hyy1 hg1c2x2
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf21 hep0 hg hg1_0 hm ho hzd badI hg1c3x0 hdl hcf hpeq hchgLo hloss hsc0x1 hsf hcr0x0 hDeq hg1c3x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf22 hep0 hg hg1_0 ho hzd badI hg1c3x0 hdl hcf hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hcr0x0 hDeq hg1c3x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf23 hep0 hg ho hzd badI hg1c3x0 hdl hcf hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hpb0x1 hwr hcr0x0 hDeq hg1c3x2
          · exact transportLeaf24 hep0 hg hh hzd badI hg1c3x0 hdl hpb1x1 hcf hff hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c3x2
          · exact transportLeaf25 hep0 hg hh hzd badI hg1c3x0 hdl hpb2x1 hcf hff hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c3x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf26 hep0 hg1_0 hm ho hyd badI hg1c3x0 hdl hcf hpeq hchgLo hloss hsc0x1 hsf hcr1x0 hDeq hg1c3x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf27 hep0 hg1_0 ho hyd badI hg1c3x0 hdl hcf hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hcr1x0 hDeq hg1c3x2
        · exact transportLeaf28 hep0 hh ho hyd badI hg1c3x0 hdl hH hcf hff hpeq hchgLo hloss hmcap hsf hpe1x0 hcr1x0 hDeq hyy1 hg1c3x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf29 hep0 hP hg1_0 hm ho badI hg1c3x0 hdl hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c3x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf30 hep0 hg hg1_0 ho hzd badI hg1c3x0 hdl hcf hpe0x0 hpeq hcr2x1 hchgLo hloss hsc1x1 hsf hDeq hg1c3x2
        · exact transportLeaf31 hep0 hg hh hyd hzd badI hg1c3x0 hdl hcf hff hpeq hcr2x0 hcr2x1 hchgLo hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c3x2

private theorem lossIFour6416_high_int
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : a = 0) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : 0 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : H = 16) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    24 * (g1 - R) ≤ 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) := by
  by_contra! bad
  have badI : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf0 hep0 hchg hg hm ho hzd badI hdl hcf hpeq hloss hsc0x1 hsf hcr0x0 hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf1 hep0 hchg hg ho hzd badI hdl hcf hpe0x0 hpeq hloss hsc1x1 hsf hcr0x0 hDeq hg1c0x1
        · exact transportLeaf32 hep0 hchg hzd badI hdl hcf ha hpeq hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf3 hep0 hP hchg hm ho badI hdl hcf hpeq hloss hsc0x1 hsf hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf4 hep0 hP hchg ho badI hdl hcf hpe0x0 hpeq hloss hsc1x1 hsf hDeq hg1c0x1
        · exact transportLeaf33 hep0 hP hchg ho badI hdl hcf ha hpeq hg1c0x0 hloss hmcap hsf hpe1x0 hDeq hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf34 hep0 hchg hg hm ho hzd badI hdl hcf hpeq hcr2x1 hloss hsc0x1 hsf hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf35 hep0 hres hchg hg hm ho hzd badI hcf ha hpe0x1 hpeq hcr2x1 hg1c0x0 hloss hsf hSeq hDeq hg1c0x1
        · exact transportLeaf36 hep0 hchg hzd badI hdl hcf ha hpeq hcr2x1 hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf7 hep0 hP hchg hm ho badI hdl hcf hpeq hloss hsc0x1 hsf hDeq hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf8 hep0 hP hchg ho badI hdl hcf hpe0x0 hpeq hloss hsc1x1 hsf hDeq hg1c1x2
        · exact transportLeaf37 hep0 hchg hzd badI hdl hratio hH hcf hVeq ha hpeq hg1c1x0 hdeq hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf7 hep0 hP hchg hm ho badI hdl hcf hpeq hloss hsc0x1 hsf hDeq hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf8 hep0 hP hchg ho badI hdl hcf hpe0x0 hpeq hloss hsc1x1 hsf hDeq hg1c1x2
        · exact transportLeaf38 hep0 hP hchg ho hyd badI hdl hcf ha hpeq hloss hmcap hsf hpe1x0 hcr1x0 hDeq hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf7 hep0 hP hchg hm ho badI hdl hcf hpeq hloss hsc0x1 hsf hDeq hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf8 hep0 hP hchg ho badI hdl hcf hpe0x0 hpeq hloss hsc1x1 hsf hDeq hg1c1x2
        · exact transportLeaf39 hep0 hchg ho hyd badI hdl hH hcf ha hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hmcap hsf hpe1x0 hDeq hg1c1x2
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf40 hep0 hP hg1_0 hm ho badI hg1c2x0 hdl hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf41 hep0 hP hg1_0 ho badI hg1c2x0 hdl hcf hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hDeq hg1c2x2
        · exact transportLeaf42 hep0 hzd badI hg1c2x0 hdl hH hcf ha hpeq hchgLo hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf40 hep0 hP hg1_0 hm ho badI hg1c2x0 hdl hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf41 hep0 hP hg1_0 ho badI hg1c2x0 hdl hcf hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hDeq hg1c2x2
        · exact transportLeaf38 hep0 hP hchg ho hyd badI hdl hcf ha hpeq hloss hmcap hsf hpe1x0 hcr1x0 hDeq hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf40 hep0 hP hg1_0 hm ho badI hg1c2x0 hdl hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf41 hep0 hP hg1_0 ho badI hg1c2x0 hdl hcf hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hDeq hg1c2x2
        · exact transportLeaf43 hep0 hchg ho hyd badI hg1c2x0 hdl hH hcf ha hpeq hcr2x0 hcr2x1 hloss hmcap hsf hpe1x0 hDeq hg1c2x2

private theorem lossIFour6416_exception_int
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 1 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : 0 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : H = 16) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    24 * (g1 - R) ≤ 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) := by
  by_contra! bad
  have badI : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (0) + 1 ≤ 24 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf0 hep0 hchg hg hm ho hzd badI hdl hcf hpeq hloss hsc0x1 hsf hcr0x0 hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf1 hep0 hchg hg ho hzd badI hdl hcf hpe0x0 hpeq hloss hsc1x1 hsf hcr0x0 hDeq hg1c0x1
        · exact transportLeaf2 hep0 hchg hg hh hzd badI hdl hcf hff hpeq hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf3 hep0 hP hchg hm ho badI hdl hcf hpeq hloss hsc0x1 hsf hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf4 hep0 hP hchg ho badI hdl hcf hpe0x0 hpeq hloss hsc1x1 hsf hDeq hg1c0x1
        · exact transportLeaf44 hep0 hchg hg1_0 hh ho hyd badI hdl hcf hff hpeq hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf3 hep0 hP hchg hm ho badI hdl hcf hpeq hloss hsc0x1 hsf hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf4 hep0 hP hchg ho badI hdl hcf hpe0x0 hpeq hloss hsc1x1 hsf hDeq hg1c0x1
        · exact transportLeaf6 hep0 hchg hh hwp hzd badI hdl hcf hff hpeq hcr2x1 hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf7 hep0 hP hchg hm ho badI hdl hcf hpeq hloss hsc0x1 hsf hDeq hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf8 hep0 hP hchg ho badI hdl hcf hpe0x0 hpeq hloss hsc1x1 hsf hDeq hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf45 hep0 hchg ha badI hdl hH hcf hpeq hmp hg1c1x0 hloss hsc1x1 hsf hpb0x1 hpe1x0 hwr hcr0x0 hDeq hg1c1x1 hg1c1x2
          · exact transportLeaf46 hep0 hchg hh ha badI hdl hpb1x1 hH hcf hpeq hmp hg1c1x0 hloss hsc1x1 hsf hpe1x0 hwr hcr0x0 hDeq hg1c1x1 hg1c1x2
          · exact transportLeaf47 hep0 hh ha badI hdl hpb2x1 hH hcf hpeq hmp hchgLo hg1c1x0 hloss hsc1x1 hsf hpe1x0 hwr hcr0x0 hDeq hg1c1x1 hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf7 hep0 hP hchg hm ho badI hdl hcf hpeq hloss hsc0x1 hsf hDeq hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf8 hep0 hP hchg ho badI hdl hcf hpe0x0 hpeq hloss hsc1x1 hsf hDeq hg1c1x2
        · exact transportLeaf48 hep0 hchg hh ho hyd badI hdl hH hcf hff hpeq hg1c1x0 hloss hmcap hsf hpe1x0 hcr1x0 hDeq hyy1 hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf7 hep0 hP hchg hm ho badI hdl hcf hpeq hloss hsc0x1 hsf hDeq hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf8 hep0 hP hchg ho badI hdl hcf hpe0x0 hpeq hloss hsc1x1 hsf hDeq hg1c1x2
        · exact transportLeaf49 hep0 hchg hh ho hyd badI hdl hH hcf hff hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hmcap hsf hpe1x0 hDeq hyy1 hg1c1x2
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf50 hep0 hP hg1_0 hh hm ha badI hg1c2x0 hdl hcf hff hpeq hchgLo hloss hsc0x1 hsf hDeq hyy1 hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf41 hep0 hP hg1_0 ho badI hg1c2x0 hdl hcf hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hDeq hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf51 hep0 hg hh ha badI hg1c2x0 hdl hcf hff hpeq hmp hchgLo hloss hsc1x1 hsf hpb0x1 hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c2x1 hg1c2x2
          · exact transportLeaf52 hep0 hh hzd badI hg1c2x0 hdl hpb1x1 hH hcf hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c2x2
          · exact transportLeaf53 hep0 hh hzd badI hg1c2x0 hdl hpb2x1 hH hcf hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf40 hep0 hP hg1_0 hm ho badI hg1c2x0 hdl hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf41 hep0 hP hg1_0 ho badI hg1c2x0 hdl hcf hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hDeq hg1c2x2
        · exact transportLeaf54 hep0 hchg hh ho hyd badI hg1c2x0 hdl hH hcf hff hpeq hloss hmcap hsf hpe1x0 hcr1x0 hDeq hyy1 hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf40 hep0 hP hg1_0 hm ho badI hg1c2x0 hdl hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf41 hep0 hP hg1_0 ho badI hg1c2x0 hdl hcf hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hDeq hg1c2x2
        · exact transportLeaf55 hep0 hh ho hyd badI hg1c2x0 hdl hH hcf hff hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hpe1x0 hDeq hyy1 hg1c2x2

private theorem lossIFour6416_three_int
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : a = 1) (hh : 2 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m + 4 ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : 18 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : H = 16) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    24 * (g1 - R) ≤ 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (-1) := by
  by_contra! bad
  have badI : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (-1) + 1 ≤ 24 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf56 hchg hm hzd badI hres hcf ha hpeq hloss hsc0x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf57 hep0 hchg hm hzd badI hres hcf ha hpe0x1 hpeq hg1c0x0 hloss hmcap hsf hSeq hwr hcr0x0 hDeq hg1c0x1
        · exact transportLeaf58 hchg hg ho hzd badI hres hcf ha hpeq hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf59 hP hchg ho badI hres hcf ha hpeq hloss hsc0x1 hsf hSeq hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf60 hep0 hchg hg1_0 hyd badI hdl hh hcf hff ha hpe0x0 hpeq hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c0x1
        · exact transportLeaf61 hep0 hchg hg1_0 ho hyd badI hdl hh hcf hff hpeq hloss hmcap hsf hpe1x0 hcr1x0 hDeq hyy1 hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf62 hchg hg hm hzd badI hres hh hcf hff hpeq hcr2x1 hloss hsc0x1 hmcap hsf hSeq hwr hDeq hyy1 hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf63 hep0 hchg hzd badI hres hcf ha hpe0x1 hpeq hcr2x1 hg1c0x0 hloss hsc1x1 hmcap hsf hSeq hwr hDeq hg1c0x1
        · exact transportLeaf64 hep0 hP hchg hwp badI hdl hh hcf hff hpeq hg1c0x0 hloss hmcap hsf hpe1x0 hDeq hyy1 hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf65 hchg hg ho hzd badI hres hh hcf hff hpeq hloss hsc0x1 hsf hSeq hcr0x0 hDeq hyy1 hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf66 hep0 hchg hg ho hzd badI hres hh hcf hff hpe0x0 hpeq hloss hsc1x1 hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c1x2
        · exact transportLeaf67 hchg hzd badI hres hH hcf ha hpeq hg1c1x0 hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf68 hchg hg1_0 ho hyd badI hres hh hcf hff hpeq hloss hsc0x1 hsf hSeq hcr1x0 hDeq hyy1 hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf69 hep0 hP hchg hm hyd badI hres hh hcf hff hpe0x1 hpeq hloss hsf hSeq hcr1x0 hDeq hyy1 hg1c1x2
        · exact transportLeaf70 hep0 hP hchg hg1_0 hyd badI hdl hh hcf hff hpeq hloss hmcap hsf hpe1x0 hcr1x0 hDeq hyy1 hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf71 hchg hg ho hzd badI hres hh hcf hff hpeq hcr2x1 hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf72 hep0 hchg hzd badI hdl hcf hpe0x0 hpeq hcr2x1 hloss hsc1x1 hmcap hsf hwr hDeq hg1c1x2
        · exact transportLeaf73 hep0 hchg hyd hzd badI hdl hh hcf hff ha hpeq hcr2x0 hcr2x1 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c1x2
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf74 hep0 hg1_0 hm hzd badI hg1c2x0 hdl hcf hpeq hchgLo hloss hsc0x1 hmcap hsf hwr hcr0x0 hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf75 hep0 hg hg1_0 hzd badI hres hg1c2x0 hh hcf hff hpe0x0 hpeq hchgLo hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c2x2
        · exact transportLeaf76 hep0 hg hzd badI hg1c2x0 hdl hh hcf hff ha hpeq hchgLo hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf77 hg1_0 ho hyd badI hres hg1c2x0 hh hcf hff hpeq hchgLo hloss hsc0x1 hsf hSeq hcr1x0 hDeq hyy1 hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf78 hep0 hm hyd badI hres hg1c2x0 hh hH hcf hff ha hpe0x1 hpeq hchgLo hloss hsf hSeq hcr1x0 hDeq hyy1 hg1c2x2
        · exact transportLeaf79 hep0 hP ho hyd badI hg1c2x0 hdl hcf ha hpeq hchgLo hloss hmcap hsf hpe1x0 hcr1x0 hDeq hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf80 hP hg1_0 ho badI hres hg1c2x0 hh hcf hff hpeq hchgLo hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf81 hep0 hP ho badI hres hg1c2x0 hdl hh hcf hff hpe0x1 hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hSeq hDeq hyy1 hg1c2x2
        · exact transportLeaf82 hep0 hg hyd hzd badI hg1c2x0 hdl hh hcf hff hpeq hcr2x0 hcr2x1 hchgLo hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c2x2

private theorem lossIFour6416_one_int
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : -1 ≤ h) (ho : -1 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep - 2 ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep - 1 ≤ a + 2 * R) ∨ th - m - 1 - a = 2 * R)
    (hmp : g - 1 - R - pb ≤ P)
    (hpb : (th - ep - h - 1 ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : -10 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : H = 16) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    24 * (g1 - R) ≤ 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) := by
  by_contra! bad
  have badI : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf83 hep0 hchg hm hzd badI hdl hcf hpeq hloss hsc0x1 hmcap hsf hwr hcr0x0 hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf84 hep0 hchg hzd badI hdl hcf hpe0x0 hpeq hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c0x1
        · exact transportLeaf85 hh hep0 hchg hg hzd badI hdl hcf hff hpeq hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf86 hh hep0 ha hchg hg1_0 hm hyd badI hdl hcf hff hpeq hloss hsc0x1 hsf hcr1x0 hDeq hyy1 hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf87 hh hres hep0 hP hchg badI hcf hff hpe0x1 hpe0x0 hpeq hg1c0x0 hloss hsc1x1 hmcap hsf hSeq hDeq hyy1 hg1c0x1
        · exact transportLeaf88 hh hep0 hP hchg hwp badI hdl hcf hff hpeq hg1c0x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf89 hep0 hchg hm hzd badI hdl hcf hpeq hcr2x1 hloss hsc0x1 hmcap hsf hwr hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf90 hep0 hchg hzd badI hdl hcf hpe0x0 hpeq hcr2x1 hloss hsc1x1 hmcap hsf hwr hDeq hg1c0x1
        · exact transportLeaf91 hh hep0 hchg hg hzd badI hdl hcf hff hpeq hcr2x1 hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf92 hep0 hchg hm hzd badI hdl hsc0x0 hcf hpeq hloss hsc0x1 hsf hwr hcr0x0 hDeq hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf93 hep0 hchg hzd badI hdl hcf hpe0x0 hpeq hloss hsc1x1 hsf hwr hsc1x0 hcr0x0 hDeq hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf94 hres ha hchg badI hratio hH hcf hVeq hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hmcap hsf hpb0x1 hSeq hpe1x0 hwr hDeq hg1c1x1 hg1c1x2
          · exact transportLeaf95 hh hres hep0 ha hchg hzd badI hpb1x1 hratio hH hcf hVeq hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
          · exact transportLeaf96 hh hep0 hchg hpb2x0 hzd badI hdl hpb2x1 hratio hH hcf hVeq hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hwr hcr0x0 hDeq hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf97 hh hep0 ha hchg hm hyd badI hdl hH hcf hff hpeq hg1c1x0 hloss hsc0x1 hsf hcr1x0 hDeq hyy1 hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf98 hh hep0 ha hchg hyd badI hdl hH hcf hff hpe0x0 hpeq hg1c1x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c1x2
        · exact transportLeaf99 hh ho hep0 hchg hyd badI hdl hH hcf hff hpeq hg1c1x0 hloss hmcap hsf hpe1x0 hcr1x0 hDeq hyy1 hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf100 hh ho hres hchg hyd badI hH hcf hff hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf101 hh ho hres hep0 hchg hyd hzd badI hH hcf hff hpe0x0 hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hsc1x1 hsf hSeq hwr hDeq hyy1 hg1c1x2
        · exact transportLeaf102 hh ho hep0 hchg hyd badI hdl hH hcf hff hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hmcap hsf hpe1x0 hDeq hyy1 hg1c1x2
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf103 hh hres hP ha badI hg1c2x0 hH hcf hff hpeq hchgLo hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf104 hh ho hres hep0 hP hzd badI hg1c2x0 hH hcf hff hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf105 hres hzd badI hg1c2x0 hH hcf hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
          · exact transportLeaf106 hh hres hep0 hzd badI hg1c2x0 hpb1x1 hH hcf hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
          · exact transportLeaf107 hh hep0 hzd badI hg1c2x0 hdl hpb2x1 hH hcf hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf108 hh hres ha hyd badI hg1c2x0 hH hcf hff hpeq hchgLo hloss hsc0x1 hsf hSeq hcr1x0 hDeq hyy1 hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf109 hh ho hres hep0 hyd badI hg1c2x0 hH hcf hff hpe0x1 hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hSeq hcr1x0 hDeq hyy1 hg1c2x2
        · exact transportLeaf110 hh ho hep0 hyd badI hg1c2x0 hdl hH hcf hff hpeq hchgLo hloss hmcap hsf hpe1x0 hcr1x0 hDeq hyy1 hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf111 hh ho hres hP badI hg1c2x0 hH hcf hff hpeq hchgLo hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf112 ho hep0 hP badI hg1c2x0 hdl hH hcf hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hDeq hg1c2x2
        · exact transportLeaf113 hh ho hep0 hchg hyd badI hg1c2x0 hdl hH hcf hff hpeq hcr2x0 hcr2x1 hloss hmcap hsf hpe1x0 hDeq hyy1 hg1c2x2

private theorem lossIFour6416_zero_int
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : -1 ≤ h) (ho : -1 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep - 2 ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep - 1 ≤ a + 2 * R) ∨ th - m - 1 - a = 2 * R)
    (hmp : g - 1 - R - pb ≤ P)
    (hpb : (th - ep - h - 1 ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : -11 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : H = 16) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    24 * (g1 - R) ≤ 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) := by
  by_contra! bad
  have badI : 11 * k - x + 5 * zz + chg + 10 * (loss - k) + 16 * P + 8 * o + (6) + 1 ≤ 24 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf83 hep0 hchg hm hzd badI hdl hcf hpeq hloss hsc0x1 hmcap hsf hwr hcr0x0 hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf84 hep0 hchg hzd badI hdl hcf hpe0x0 hpeq hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c0x1
        · exact transportLeaf85 hh hep0 hchg hg hzd badI hdl hcf hff hpeq hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf114 ho hep0 hP hchg hm badI hdl hcf hpeq hloss hsc0x1 hsf hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf115 hh hep0 hP hchg badI hdl hcf hff hpe0x1 hpe0x0 hpeq hg1c0x0 hloss hsc1x1 hsf hsc1x0 hDeq hyy1 hg1c0x1
        · exact transportLeaf116 hh hep0 hP hchg hyd badI hdl hcf hff hpeq hg1c0x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf89 hep0 hchg hm hzd badI hdl hcf hpeq hcr2x1 hloss hsc0x1 hmcap hsf hwr hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf90 hep0 hchg hzd badI hdl hcf hpe0x0 hpeq hcr2x1 hloss hsc1x1 hmcap hsf hwr hDeq hg1c0x1
        · exact transportLeaf91 hh hep0 hchg hg hzd badI hdl hcf hff hpeq hcr2x1 hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf92 hep0 hchg hm hzd badI hdl hsc0x0 hcf hpeq hloss hsc0x1 hsf hwr hcr0x0 hDeq hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf117 hh hres hep0 hchg hg hzd badI hcf hff hpe0x0 hpeq hloss hsc1x1 hsf hSeq hwr hsc1x0 hcr0x0 hDeq hyy1 hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf118 hep0 ha hchg badI hdl hratio hH hcf hVeq hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x1 hg1c1x2
          · exact transportLeaf119 hh hep0 ha hchg badI hdl hpb1x1 hratio hH hcf hVeq hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x1 hg1c1x2
          · exact transportLeaf96 hh hep0 hchg hpb2x0 hzd badI hdl hpb2x1 hratio hH hcf hVeq hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hwr hcr0x0 hDeq hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf120 hh hres ha hchg hyd badI hH hcf hff hpeq hg1c1x0 hloss hsc0x1 hsf hSeq hcr1x0 hDeq hyy1 hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf121 hh hep0 ha hchg hm hyd badI hdl hH hcf hff hpe0x1 hpeq hg1c1x0 hloss hsf hcr1x0 hDeq hyy1 hg1c1x2
        · exact transportLeaf99 hh ho hep0 hchg hyd badI hdl hH hcf hff hpeq hg1c1x0 hloss hmcap hsf hpe1x0 hcr1x0 hDeq hyy1 hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf122 hh ho hres hchg hyd badI hH hcf hff hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf123 ho hep0 hchg hyd badI hdl hH hcf hpe0x0 hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hsc1x1 hsf hDeq hg1c1x2
        · exact transportLeaf102 hh ho hep0 hchg hyd badI hdl hH hcf hff hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hmcap hsf hpe1x0 hDeq hyy1 hg1c1x2
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf124 hh ho hres hP badI hg1c2x0 hH hcf hff hpeq hchgLo hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf125 hh ho hres hep0 hP hzd badI hg1c2x0 hH hcf hff hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf126 hep0 hzd badI hg1c2x0 hdl hH hcf hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hpb0x1 hwr hcr0x0 hDeq hg1c2x2
          · exact transportLeaf127 hh hep0 hzd badI hg1c2x0 hdl hpb1x1 hH hcf hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c2x2
          · exact transportLeaf128 hh hep0 ha badI hg1c2x0 hdl hpb2x1 hH hcf hpeq hmp hchgLo hloss hsc1x1 hsf hpe1x0 hwr hcr0x0 hDeq hg1c2x1 hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf129 hh ho hres hchg hyd badI hg1c2x0 hH hcf hff hpeq hloss hsc0x1 hsf hSeq hcr1x0 hDeq hyy1 hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf130 hh ho hres hep0 hchg hyd badI hg1c2x0 hH hcf hff hpe0x1 hpe0x0 hpeq hloss hsc1x1 hsf hSeq hcr1x0 hDeq hyy1 hg1c2x2
        · exact transportLeaf110 hh ho hep0 hyd badI hg1c2x0 hdl hH hcf hff hpeq hchgLo hloss hmcap hsf hpe1x0 hcr1x0 hDeq hyy1 hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf131 hh hres hP ha badI hg1c2x0 hH hcf hff hpeq hchgLo hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf132 ho hep0 hyd badI hg1c2x0 hdl hH hcf hpe0x0 hpeq hcr2x0 hcr2x1 hchgLo hloss hsc1x1 hsf hDeq hg1c2x2
        · exact transportLeaf133 hh ho hep0 hyd badI hg1c2x0 hdl hH hcf hff hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hpe1x0 hDeq hyy1 hg1c2x2
theorem TerminalPointRows.loss_I_Four6416 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (az orderH charge : ℤ) (hH : orderH = 16)
    (ratioOrder : 4 * az = n.secondDenominator + 4 * n.terminalDenominator +
      3 * n.terminalVOrder - n.resultantDirection - n.finalSource)
    (chargeNonnegative : 0 ≤ charge) (chargeLower : n.secondNumerator - orderH ≤ charge)
    (g1ZeroOrH : n.secondNumerator ≤ 0 ∨ orderH ≤ n.secondNumerator)
    (g1HOr2H : n.secondNumerator ≤ orderH ∨ 2 * orderH ≤ n.secondNumerator)
    (ratioGap : 16 * az ≤ 5 * orderH ∨ 6 * orderH ≤ 16 * az) :
    24 * (n.secondNumerator - n.firstDirection) ≤ 11 * n.determinant - n.terminalDenominator + 5 * n.finalSource + charge + 10 * n.signedCost + 16 * n.crossOrder + 8 * n.firstCoefficient + k.lossIBonusFour6416 := by
  have hsc := hsc_of data
  have hpe := hpe_of data
  have hpb := hpb_of (k := k) (n := n)
  have hg1_ext : k.isNode = 0 →
      (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨ (n.secondNumerator = 0 ∧ n.finalSource = 1) ∨
      (n.secondNumerator = orderH ∧ n.secondDenominator = 0 ∧ n.finalSource = 0) ∨
      (2 * orderH ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 0) := by
    intro hk
    have hg0 := data.second_numerator_nonneg
    rcases g1ZeroOrH with h0 | h1
    · have h0' : n.secondNumerator = 0 := by omega
      rcases data.second_source_simple with hz | hz
      · exact Or.inl ⟨h0', hz⟩
      · exact Or.inr (Or.inl ⟨h0', hz⟩)
    · have hzd : n.secondDenominator = 0 := by rcases data.coprime_second with h | h <;> omega
      have hzz := data.exteriorY1 hk (by omega)
      rcases g1HOr2H with hle | hge
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, hzd, hzz⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hge, hzd, hzz⟩))
  have hg1_node : k.isNode = 1 →
      (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨
      (n.secondNumerator = orderH ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) ∨
      (2 * orderH ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) := by
    intro hk
    have hg0 := data.second_numerator_nonneg
    have hzz := data.originY1 hk
    rcases g1ZeroOrH with h0 | h1
    · have h0' : n.secondNumerator = 0 := by omega
      rw [h0'] at hzz; simp at hzz; exact Or.inl ⟨h0', hzz⟩
    · have hzd : n.secondDenominator = 0 := by rcases data.coprime_second with h | h <;> omega
      rw [ite_eq_left (by omega)] at hzz
      rcases g1HOr2H with hle | hge
      · exact Or.inr (Or.inl ⟨by omega, hzd, hzz⟩)
      · exact Or.inr (Or.inr ⟨hge, hzd, hzz⟩)
  cases k with
  | exterior =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusFour6416, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossIFour6416_exterior_int
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
       charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_ext rfl) ratioGap
    unfold TerminalPointNumbers.signedCost
    linarith only [hgoal]
  | high =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusFour6416, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossIFour6416_high_int
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      (data.high_leading rfl) (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.high_resultant rfl (Or.inl rfl); omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap
    unfold TerminalPointNumbers.signedCost
    linarith only [hgoal]
  | exception =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusFour6416, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossIFour6416_exception_int
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      (data.exception_leading rfl) (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap
    unfold TerminalPointNumbers.signedCost
    linarith only [hgoal]
  | three =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusFour6416, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossIFour6416_three_int
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      (data.three_leading rfl) (data.three_middle rfl)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg (data.three_effective_pole_cap rfl)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.three_resultant rfl; omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap
    unfold TerminalPointNumbers.signedCost
    linarith only [hgoal]
  | one =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusFour6416, mul_one] at hsc hpe hpb ⊢
    have hgoal := lossIFour6416_one_int
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.one_resultant rfl; omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap
    unfold TerminalPointNumbers.signedCost
    linarith only [hgoal]
  | zero =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusFour6416, mul_one] at hsc hpe hpb ⊢
    have hgoal := lossIFour6416_zero_int
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.zero_resultant rfl; omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap
    unfold TerminalPointNumbers.signedCost
    linarith only [hgoal]

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
