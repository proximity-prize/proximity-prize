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

/-- Site bonuses for `9*(g1 - R) <= 2*k + 26*D + 8*Y + 3*chg + bonus`. -/
def TerminalSiteKind.lossIBonusX06416 : TerminalSiteKind → ℤ
  | .three => -43
  | .one => 20
  | .zero => 30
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

private theorem transportLeaf0 {o g g1 zd wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ zd) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : o = 2 * e2 + zz) (u12 : wp = g + zd) (u13 : x = e2 + wp) (u14 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf1 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 0 ≤ zd) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf2 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ wp) (u4 : 0 ≤ zd) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  omega

private theorem transportLeaf3 {o g1 wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ wp) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 0) (u10 : o = 2 * e2 + zz) (u11 : x = e2 + wp) (u12 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12]

private theorem transportLeaf4 {a h o g1 wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ wp) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf5 {a o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 0 ≤ chg) (u3 : 2 * ep ≤ k) (u4 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : P = e2 + 2 * wp) (u6 : fw = wp + (R - g1)) (u7 : g - R - pb ≤ P) (u8 : g1 = 0) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : pb = 0) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf6 {h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ th - ep - h) (u5 : 0 ≤ wp) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 0) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf7 {h o g g1 yd P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 0 ≤ yd) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : wp = g1 + yd) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  have cg30raw : 5*((1)*o + (-1)*g1 + (-1)*wp + (-2)*e2 + (1)*loss + (1)*fw) ≤ (2:ℤ) := by linarith only [u0, u13, u11, u16, u15, u7, u10, u9, u3, u5, u2, u12, u19, u17, u4, u14]
  have cg30 : (1)*o + (-1)*g1 + (-1)*wp + (-2)*e2 + (1)*loss + (1)*fw ≤ (0:ℤ) := by
    clear * - cg30raw
    omega
  linarith only [cg30, u0, u1, u10, u12, u13, u14, u15, u16, u17, u18, u19, u2, u4, u5, u6, u8]

private theorem transportLeaf8 {o g1 P wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : o = 2 * e2 + zz) (u12 : x = e2 + wp) (u13 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf9 {a h o g1 P wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf10 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ h) (u4 : 0 ≤ zd) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g + zd ≤ wp) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  omega

private theorem transportLeaf11 {o g1 P wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : o = 2 * e2 + zz) (u12 : x = e2 + wp) (u13 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf12 {a h o g1 P wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf13 {a h o g g1 zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep chg az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ h) (u5 : 0 ≤ zd) (u6 : 2 * ep ≤ k) (u7 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : Vv = kr - 2 * x) (u11 : a + h = 2 * o + yy) (u12 : fw = wp + (R - g1)) (u13 : g1 = 0) (u14 : k = 2 * kr) (u15 : loss = -(o + 2 * fw)) (u16 : m ≤ 2 * th) (u17 : o = 2 * e2 + zz) (u18 : sc = k + R - g1) (u19 : th - m - a = 2 * R) (u20 : th = o + 2 * g) (u21 : wp = g + zd) (u22 : x = e2 + wp) (u23 : yy ≤ 1) (u24 : zz = 1) : False := by
  have cg40raw : 2*((-1)*a + (-1)*h + (3)*o + (1)*g + (-1)*P + (1)*wp + (1)*m + (1)*yy + (-1)*zz + (-1)*e2 + (-2)*th + (-2)*kr + (-1)*R + (1)*x + (1)*Vv + (-1)*az) ≤ (1:ℤ) := by linarith only [u24, u11, u10, u1, u9, u18, u22, u5, u16, u20, u19, u14, u6, u7, u4, u13, u17, u0, u23, u3]
  have cg40 : (-1)*a + (-1)*h + (3)*o + (1)*g + (-1)*P + (1)*wp + (1)*m + (1)*yy + (-1)*zz + (-1)*e2 + (-2)*th + (-2)*kr + (-1)*R + (1)*x + (1)*Vv + (-1)*az ≤ (0:ℤ) := by
    clear * - cg40raw
    omega
  have cg41raw : 3*((-1)*a + (-1)*h + (1)*o + (-1)*g + (-1)*zd + (-1)*P + (1)*yy + (-1)*zz + (-2)*e2 + (-2)*k + (-3)*R + (1)*sc + (1)*ep) ≤ (2:ℤ) := by linarith only [u9, u19, u20, u10, u14, u5, u11, u23, u0, u18, u7, u4, u22, u24, u13, u6, cg40, u17, u1, u3]
  have cg41 : (-1)*a + (-1)*h + (1)*o + (-1)*g + (-1)*zd + (-1)*P + (1)*yy + (-1)*zz + (-2)*e2 + (-2)*k + (-3)*R + (1)*sc + (1)*ep ≤ (0:ℤ) := by
    clear * - cg41raw
    omega
  have cg42raw : 24*((-1)*h + (-6)*g1 + (-1)*zd + (-1)*P + (-2)*wp + (1)*m + (1)*yy + (7)*zz + (1)*e2 + (-2)*th + (1)*k + (2)*kr + (2)*loss + (7)*R + (2)*fw + (11)*x + (-3)*Vv + (3)*az) ≤ (-1:ℤ) := by linarith only [u9, u21, u24, u2, u1, u22, u5, u11, u15, u10, u8, u16, u19, u23, u18, u17, u13, u20, u12, u4, u7, u14, u3]
  have cg42 : (-1)*h + (-6)*g1 + (-1)*zd + (-1)*P + (-2)*wp + (1)*m + (1)*yy + (7)*zz + (1)*e2 + (-2)*th + (1)*k + (2)*kr + (2)*loss + (7)*R + (2)*fw + (11)*x + (-3)*Vv + (3)*az ≤ (-1:ℤ) := by
    clear * - cg42raw
    omega
  linarith only [cg41, cg42, u0, u1, u10, u11, u12, u13, u14, u15, u17, u18, u19, u2, u20, u21, u22, u23, u24, u3, u4, u5, u7, u8, u9]

private theorem transportLeaf14 {a h o g g1 P wp yy zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ P) (u1 : 0 ≤ a) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ o) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : th - ep - h ≤ 0) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf15 {h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf16 {h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ h) (u5 : 0 ≤ o) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf17 {a h o g g1 zd wp m yy zz e2 th k kr loss R fw x Vv sc ep chg az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 0 ≤ zd) (u6 : 2 * ep ≤ k) (u7 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : Vv = kr - 2 * x) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g + zd ≤ wp) (u13 : g1 = 0) (u14 : k = 2 * kr) (u15 : loss = -(o + 2 * fw)) (u16 : m ≤ 2 * th) (u17 : o = 2 * e2 + zz) (u18 : sc = k + R - g1) (u19 : th - m - a = 2 * R) (u20 : th = o + 2 * g) (u21 : x = e2 + wp) (u22 : yy ≤ 1) (u23 : zz = 1) : False := by
  have cg37raw : 328*((-1)*h + (2)*o + (-21)*g1 + (2)*m + (1)*yy + (16)*zz + (-1)*e2 + (-2)*th + (4)*k + (-2)*kr + (4)*loss + (22)*R + (44)*x + (1)*Vv + (-1)*sc + (-1)*ep + (1)*chg + (-1)*az) ≤ (-423:ℤ) := by linarith only [u4, u1, u19, u20, u15, u13, u16, u18, u9, u11, u10, u23, u14, u21, u3, u17, u22, u7, u2, u8, u6, u0, u5]
  have cg37 : (-1)*h + (2)*o + (-21)*g1 + (2)*m + (1)*yy + (16)*zz + (-1)*e2 + (-2)*th + (4)*k + (-2)*kr + (4)*loss + (22)*R + (44)*x + (1)*Vv + (-1)*sc + (-1)*ep + (1)*chg + (-1)*az ≤ (-2:ℤ) := by
    clear * - cg37raw
    omega
  have cg40raw : 2*((1)*a + (-2)*o + (-1)*g + (1)*m + (-1)*th + (1)*R) ≤ (1:ℤ) := by linarith only [u3, u20, u10, u22, u16, u19, u4]
  have cg40 : (1)*a + (-2)*o + (-1)*g + (1)*m + (-1)*th + (1)*R ≤ (0:ℤ) := by
    clear * - cg40raw
    omega
  have cg41raw : 137*((-1)*a + (-2)*h + (3)*o + (-2)*g + (-17)*g1 + (1)*zd + (-1)*wp + (3)*m + (2)*yy + (11)*zz + (-3)*e2 + (-2)*th + (4)*k + (-4)*kr + (3)*loss + (17)*R + (37)*x + (3)*Vv + (-2)*sc + (-1)*ep + (-3)*az) ≤ (-119:ℤ) := by linarith only [u15, u20, u2, u23, u21, cg37, u9, u11, u12, u7, u18, u0, u13, u10, u19, u16, u3, u14, u17, u1, u6, u22, cg40]
  have cg41 : (-1)*a + (-2)*h + (3)*o + (-2)*g + (-17)*g1 + (1)*zd + (-1)*wp + (3)*m + (2)*yy + (11)*zz + (-3)*e2 + (-2)*th + (4)*k + (-4)*kr + (3)*loss + (17)*R + (37)*x + (3)*Vv + (-2)*sc + (-1)*ep + (-3)*az ≤ (-1:ℤ) := by
    clear * - cg41raw
    omega
  have cg43raw : 2*((-1)*o + (1)*zz + (1)*e2) ≤ (1:ℤ) := by linarith only [u23, u17, u4]
  have cg43 : (-1)*o + (1)*zz + (1)*e2 ≤ (0:ℤ) := by
    clear * - cg43raw
    omega
  have cg45raw : 17*((-1)*o + (-1)*g + (-2)*g1 + (1)*m + (1)*zz + (-1)*k + (2)*kr + (1)*loss + (1)*R + (1)*fw + (5)*x + (2)*Vv + (-1)*sc + (-1)*ep + (-3)*az) ≤ (11:ℤ) := by linarith only [cg41, u2, u0, u3, u11, u14, u10, u17, u13, u19, u6, u20, u15, u23, u21, u22, u7, u9, cg40, u18, u5]
  have cg45 : (-1)*o + (-1)*g + (-2)*g1 + (1)*m + (1)*zz + (-1)*k + (2)*kr + (1)*loss + (1)*R + (1)*fw + (5)*x + (2)*Vv + (-1)*sc + (-1)*ep + (-3)*az ≤ (0:ℤ) := by
    clear * - cg45raw
    omega
  have cg46raw : 248*((1)*a + (-1)*o + (2)*g + (-5)*g1 + (1)*zd + (-1)*wp + (2)*m + (5)*zz + (1)*e2 + (-3)*th + (-1)*k + (3)*kr + (1)*loss + (6)*R + (12)*x + (2)*Vv + (-1)*sc + (-4)*az) ≤ (119:ℤ) := by linarith only [u11, cg37, u12, cg43, u7, u19, u22, u21, u18, u9, u16, u23, u20, u10, u3, u15, u1, u13, u17, u14, cg45, u6, u5]
  have cg46 : (1)*a + (-1)*o + (2)*g + (-5)*g1 + (1)*zd + (-1)*wp + (2)*m + (5)*zz + (1)*e2 + (-3)*th + (-1)*k + (3)*kr + (1)*loss + (6)*R + (12)*x + (2)*Vv + (-1)*sc + (-4)*az ≤ (0:ℤ) := by
    clear * - cg46raw
    omega
  have cg49raw : 2*((-12)*g1 + (11)*zz + (1)*e2 + (1)*k + (3)*loss + (12)*R + (1)*fw + (25)*x + (1)*ep + (1)*chg) ≤ (-1:ℤ) := by linarith only [u5, u8, u12, u2, cg43, u21, u15, u6]
  have cg49 : (-12)*g1 + (11)*zz + (1)*e2 + (1)*k + (3)*loss + (12)*R + (1)*fw + (25)*x + (1)*ep + (1)*chg ≤ (-1:ℤ) := by
    clear * - cg49raw
    omega
  have cg51raw : 7*((1)*a + (-2)*o + (-4)*g1 + (2)*zd + (-2)*wp + (3)*m + (3)*zz + (-4)*th + (-1)*k + (2)*kr + (2)*loss + (5)*R + (2)*fw + (14)*x + (4)*Vv + (-2)*sc + (1)*ep + (-7)*az) ≤ (-5:ℤ) := by linarith only [u11, u18, u15, u13, u20, cg45, u9, u23, u19, u17, u16, cg43, u14, u6, u7, cg40, u21, u2, u12, cg46]
  have cg51 : (1)*a + (-2)*o + (-4)*g1 + (2)*zd + (-2)*wp + (3)*m + (3)*zz + (-4)*th + (-1)*k + (2)*kr + (2)*loss + (5)*R + (2)*fw + (14)*x + (4)*Vv + (-2)*sc + (1)*ep + (-7)*az ≤ (-1:ℤ) := by
    clear * - cg51raw
    omega
  have cg52raw : 5*((-1)*h + (-1)*o + (1)*g + (-6)*g1 + (1)*zd + (3)*m + (1)*yy + (7)*zz + (3)*e2 + (-4)*th + (-2)*k + (4)*kr + (1)*loss + (6)*R + (-1)*fw + (8)*x + (-2)*az) ≤ (4:ℤ) := by linarith only [u19, u20, u21, u16, u23, u10, u18, u14, u3, cg51, cg43, cg45, u7, u15, u11, u9, u13, u17, u22, u12, cg46]
  have cg52 : (-1)*h + (-1)*o + (1)*g + (-6)*g1 + (1)*zd + (3)*m + (1)*yy + (7)*zz + (3)*e2 + (-4)*th + (-2)*k + (4)*kr + (1)*loss + (6)*R + (-1)*fw + (8)*x + (-2)*az ≤ (0:ℤ) := by
    clear * - cg52raw
    omega
  linarith only [cg43, cg45, cg49, cg52, u1, u10, u11, u12, u13, u14, u15, u17, u18, u19, u2, u20, u21, u22, u23, u3, u5, u6, u7, u9]

private theorem transportLeaf18 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 2 * ep ≤ k) (u4 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : ep ≤ th - m) (u6 : fw = wp + (R - g1)) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th) (u9 : m ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : th = o + 2 * g) (u12 : wp = g + zd) (u13 : x = e2 + wp) (u14 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf19 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 0 ≤ chg) (u3 : 0 ≤ zd) (u4 : 16 * az ≤ 5 * H) (u5 : 16 ≤ H) (u6 : 2 * ep ≤ k) (u7 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : Vv = kr - 2 * x) (u10 : fw = wp + (R - g1)) (u11 : g1 = H) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g + zd) (u20 : x = e2 + wp) (u21 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf20 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc pb chg H az : ℤ} (u0 : 0 ≤ a) (u1 : 0 ≤ chg) (u2 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u3 : 6 * H ≤ 16 * az) (u4 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : P = e2 + 2 * wp) (u6 : Vv = kr - 2 * x) (u7 : fw = wp + (R - g1)) (u8 : g - R - pb ≤ P) (u9 : g1 = H) (u10 : k = 2 * kr) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : zd = 0) (u21 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf21 {h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ zd) (u4 : 2 * pb - (th - ep - h) = 0) (u5 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u6 : 6 * H ≤ 16 * az) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : Vv = kr - 2 * x) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = H) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : m ≤ 2 * th) (u17 : o = 2 * e2 + zz) (u18 : sc = k + R - g1) (u19 : th = o + 2 * g) (u20 : wp = g + zd) (u21 : x = e2 + wp) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf22 {h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ th - ep - h) (u4 : 0 ≤ zd) (u5 : 2 * pb - (th - ep - h) = 1) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : 6 * H ≤ 16 * az) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : Vv = kr - 2 * x) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = H) (u14 : k = 2 * kr) (u15 : loss = -(o + 2 * fw)) (u16 : loss ≤ 2 * m - th) (u17 : o = 2 * e2 + zz) (u18 : sc = k + R - g1) (u19 : th = o + 2 * g) (u20 : wp = g + zd) (u21 : x = e2 + wp) : False := by
  omega

private theorem transportLeaf23 {o g1 yd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : fw = wp + (R - g1)) (u9 : g1 = H) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf24 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf25 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf26 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 0) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf27 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf28 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : ep ≤ th - m) (u8 : fw = wp + (R - g1)) (u9 : g + zd ≤ wp) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : o = 2 * e2 + zz) (u13 : th = o + 2 * g) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf29 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 0 ≤ zd) (u6 : 16 ≤ H) (u7 : 2 * ep ≤ k) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf30 {o g g1 zd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 16 ≤ H) (u6 : 2 * H ≤ g1) (u7 : 2 * ep ≤ k) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf31 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 16 ≤ H) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : ep ≤ th - m) (u7 : fw = wp + (R - g1)) (u8 : g1 - H ≤ chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf32 {o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 2 * H ≤ g1) (u3 : 2 * ep ≤ k) (u4 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : P = e2 + 2 * wp) (u6 : fw = wp + (R - g1)) (u7 : g - R - pb ≤ P) (u8 : g1 - H ≤ chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : pb = 0) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf33 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ zd) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf34 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ zd) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 1) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf35 {o g1 yd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : fw = wp + (R - g1)) (u9 : g1 - H ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf36 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf37 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf38 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 0) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf39 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf40 {o g1 P wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf41 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 - H ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf42 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 16 ≤ H) (u6 : 2 * H ≤ g1) (u7 : 2 * ep ≤ k) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf43 {a o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 2 * ep ≤ k) (u4 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : a = 0) (u6 : fw = wp + (R - g1)) (u7 : g1 = 0) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : th - m - a = 2 * R) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf44 {a o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ o) (u3 : 0 ≤ wp) (u4 : 2 * ep ≤ k) (u5 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : P = e2 + 2 * wp) (u7 : a = 0) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf45 {a h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ wp) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a = 0) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf46 {a h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ wp) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a = 0) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf47 {a o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 2 * ep ≤ k) (u4 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : a = 0) (u6 : fw = wp + (R - g1)) (u7 : g + zd ≤ wp) (u8 : g1 = 0) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf48 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : o = 2 * e2 + zz) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf49 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 16 * az ≤ 5 * H) (u4 : 16 ≤ H) (u5 : 2 * ep ≤ k) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : Vv = kr - 2 * x) (u9 : a = 0) (u10 : fw = wp + (R - g1)) (u11 : g1 = H) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g + zd) (u20 : x = e2 + wp) (u21 : zz = 1) : False := by
  omega

private theorem transportLeaf50 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc pb chg H az : ℤ} (u0 : 0 ≤ chg) (u1 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u2 : 6 * H ≤ 16 * az) (u3 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u4 : P = e2 + 2 * wp) (u5 : Vv = kr - 2 * x) (u6 : a = 0) (u7 : fw = wp + (R - g1)) (u8 : g - R - pb ≤ P) (u9 : g1 = H) (u10 : k = 2 * kr) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : zd = 0) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf51 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 2 * pb - (th - ep - h) = 0) (u3 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u4 : 6 * H ≤ 16 * az) (u5 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : P = e2 + 2 * wp) (u7 : Vv = kr - 2 * x) (u8 : a = 0) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 - H ≤ chg) (u12 : g1 = H) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th - m - a = 2 * R) (u19 : th = o + 2 * g) (u20 : wp = g + zd) (u21 : x = e2 + wp) (u22 : zd = 0) (u23 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23]

private theorem transportLeaf52 {a h o g1 zd wp m yy zz e2 th k kr loss R fw x Vv sc ep chg H az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ o) (u3 : 0 ≤ th - ep - h) (u4 : 0 ≤ yy) (u5 : 0 ≤ zd) (u6 : 16 * az ≤ 5 * H) (u7 : 2 * ep ≤ k) (u8 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u9 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u10 : Vv = kr - 2 * x) (u11 : a + h = 2 * o + yy) (u12 : a = 0) (u13 : fw = wp + (R - g1)) (u14 : g1 = H) (u15 : k = 2 * kr) (u16 : loss = -(o + 2 * fw)) (u17 : loss ≤ 2 * m - th) (u18 : o = 2 * e2 + zz) (u19 : sc = k + R - g1) (u20 : th - m - a = 2 * R) (u21 : x = e2 + wp) (u22 : zz = 1) : False := by
  omega

private theorem transportLeaf53 {a h o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ th - ep - h) (u4 : 0 ≤ zd) (u5 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u6 : 6 * H ≤ 16 * az) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : Vv = kr - 2 * x) (u9 : a = 0) (u10 : fw = wp + (R - g1)) (u11 : g1 = H) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g + zd) (u20 : x = e2 + wp) (u21 : zz = 1) : False := by
  omega

private theorem transportLeaf54 {o g1 P wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 2 * ep ≤ k) (u5 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : g1 - H ≤ chg) (u9 : g1 = H) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : x = e2 + wp) (u14 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf55 {a o g1 yd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 16 ≤ H) (u4 : 2 * ep ≤ k) (u5 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : a = 0) (u7 : ep ≤ a + 2 * R) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf56 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 - H ≤ chg) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf57 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf58 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf59 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 16 ≤ H) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : ep ≤ th - m) (u8 : fw = wp + (R - g1)) (u9 : g + zd = g1 + yd) (u10 : g + zd ≤ wp) (u11 : g1 - H ≤ chg) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf60 {a o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 16 ≤ H) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : a = 0) (u8 : fw = wp + (R - g1)) (u9 : g + zd = g1 + yd) (u10 : g + zd ≤ wp) (u11 : g1 - H ≤ chg) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf61 {o g1 P wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf62 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 - H ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf63 {a o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 2 * H ≤ g1) (u3 : 2 * ep ≤ k) (u4 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : a = 0) (u6 : fw = wp + (R - g1)) (u7 : g1 - H ≤ chg) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : th - m - a = 2 * R) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  omega

private theorem transportLeaf64 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf65 {o g g1 yd P wp m zz e2 k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 - H ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf66 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 0) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf67 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf68 {a h o g1 P wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf69 {a o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : a = 0) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf70 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ h) (u4 : 0 ≤ zd) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  omega

private theorem transportLeaf71 {a o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 1 ≤ a) (u3 : 2 * ep ≤ k) (u4 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : P = e2 + 2 * wp) (u6 : fw = wp + (R - g1)) (u7 : g - R - pb ≤ P) (u8 : g1 = 0) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : pb = 0) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf72 {a h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 1 ≤ a) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf73 {a h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 1 ≤ a) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 1) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf74 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 2 * ep ≤ k) (u4 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : ep ≤ th - m) (u6 : fw = wp + (R - g1)) (u7 : g + zd ≤ wp) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : th = o + 2 * g) (u13 : x = e2 + wp) (u14 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf75 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ wp) (u4 : 0 ≤ zd) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g + zd ≤ wp) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  omega

private theorem transportLeaf76 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 1 ≤ a) (u4 : 16 * az ≤ 5 * H) (u5 : 2 * ep ≤ k) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : Vv = kr - 2 * x) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = H) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : o = 2 * e2 + zz) (u17 : pb = 0) (u18 : sc = k + R - g1) (u19 : th - m - a = 2 * R) (u20 : th = o + 2 * g) (u21 : wp = g + zd) (u22 : x = e2 + wp) (u23 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23]

private theorem transportLeaf77 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc pb chg H az : ℤ} (u0 : 0 ≤ chg) (u1 : 1 ≤ a) (u2 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u3 : 6 * H ≤ 16 * az) (u4 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : P = e2 + 2 * wp) (u6 : Vv = kr - 2 * x) (u7 : fw = wp + (R - g1)) (u8 : g - R - pb ≤ P) (u9 : g1 = H) (u10 : k = 2 * kr) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : zd = 0) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf78 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ zd) (u4 : 1 ≤ a) (u5 : 16 * az ≤ 5 * H) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 0) (u8 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u9 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u10 : P = e2 + 2 * wp) (u11 : Vv = kr - 2 * x) (u12 : fw = wp + (R - g1)) (u13 : g - R - pb ≤ P) (u14 : g1 = H) (u15 : k = 2 * kr) (u16 : loss = -(o + 2 * fw)) (u17 : loss ≤ 2 * m - th) (u18 : o = 2 * e2 + zz) (u19 : sc = k + R - g1) (u20 : th - m - a = 2 * R) (u21 : th = o + 2 * g) (u22 : wp = g + zd) (u23 : x = e2 + wp) (u24 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24]

private theorem transportLeaf79 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 1 ≤ a) (u4 : 2 * pb - (th - ep - h) = 0) (u5 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u6 : 6 * H ≤ 16 * az) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : Vv = kr - 2 * x) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = H) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th - m - a = 2 * R) (u19 : th = o + 2 * g) (u20 : wp = g + zd) (u21 : x = e2 + wp) (u22 : zd = 0) (u23 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23]

private theorem transportLeaf80 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 1 ≤ a) (u4 : 16 * az ≤ 5 * H) (u5 : 16 ≤ H) (u6 : 2 * ep ≤ k) (u7 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : Vv = kr - 2 * x) (u10 : fw = wp + (R - g1)) (u11 : g1 = H) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g + zd) (u20 : x = e2 + wp) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf81 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 1 ≤ a) (u4 : 2 * pb - (th - ep - h) = 1) (u5 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u6 : 6 * H ≤ 16 * az) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : Vv = kr - 2 * x) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = H) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th - m - a = 2 * R) (u19 : th = o + 2 * g) (u20 : wp = g + zd) (u21 : x = e2 + wp) (u22 : zd = 0) (u23 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23]

private theorem transportLeaf82 {a h o g1 yd wp m yy zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ m) (u4 : 0 ≤ yd) (u5 : 1 ≤ a) (u6 : 16 ≤ H) (u7 : 2 * ep ≤ k) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 0) (u14 : o = 2 * e2 + zz) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf83 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf84 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf85 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 0) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf86 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf87 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : th = o + 2 * g) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf88 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 0 ≤ zd) (u6 : 16 ≤ H) (u7 : 2 * ep ≤ k) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf89 {a o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 1 ≤ a) (u2 : 2 * H ≤ g1) (u3 : 2 * ep ≤ k) (u4 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : P = e2 + 2 * wp) (u6 : fw = wp + (R - g1)) (u7 : g - R - pb ≤ P) (u8 : g1 - H ≤ chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : o = 2 * e2 + zz) (u12 : pb = 0) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : zd = 0) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf90 {a h o g g1 P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 1 ≤ a) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf91 {a h o g g1 P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 1 ≤ a) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 1) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf92 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf93 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 - H ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf94 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 16 ≤ H) (u6 : 2 * H ≤ g1) (u7 : 2 * ep ≤ k) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf95 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u5 : a = 1) (u6 : fw = wp + (R - g1)) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 0) (u9 : m + 4 ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf96 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ zd) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 2 ≤ h) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : m + 4 ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf97 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ wp) (u2 : 0 ≤ zd) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 2 ≤ h) (u5 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g1 = 0) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : m + 4 ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf98 {a h o g1 wp yy zz e2 k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ wp) (u2 : 18 ≤ a + zz + 4 * sc) (u3 : 2 ≤ h) (u4 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u5 : a + h = 2 * o + yy) (u6 : a = 1) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 0) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : x = e2 + wp) (u13 : yy ≤ 1) (u14 : zz = 0) : False := by
  omega

private theorem transportLeaf99 {a h o g1 wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ wp) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 2 ≤ h) (u5 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u6 : a + h = 2 * o + yy) (u7 : a = 1) (u8 : ep ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : m + 4 ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th ≤ 2 * m) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  omega

private theorem transportLeaf100 {a o g g1 P wp m zz e2 th k loss R fw x sc pb chg : ℤ} (u0 : 0 ≤ chg) (u1 : 18 ≤ a + zz + 4 * sc) (u2 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u3 : P = e2 + 2 * wp) (u4 : a = 1) (u5 : fw = wp + (R - g1)) (u6 : g - R - pb ≤ P) (u7 : g1 = 0) (u8 : loss = -(o + 2 * fw)) (u9 : m + 4 ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : pb = 0) (u12 : sc = k + R - g1) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : th ≤ 2 * m) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  omega

private theorem transportLeaf101 {a h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 2 * ep ≤ k) (u3 : 2 * pb - (th - ep - h) = 0) (u4 : 2 ≤ h) (u5 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u6 : P = e2 + 2 * wp) (u7 : a = 1) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : m + 4 ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : th ≤ 2 * m) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  omega

private theorem transportLeaf102 {a h o g g1 P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ wp) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 2 * pb - (th - ep - h) = 1) (u5 : 2 ≤ h) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : a = 1) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : m + 4 ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 0) : False := by
  omega

private theorem transportLeaf103 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u5 : a = 1) (u6 : fw = wp + (R - g1)) (u7 : g + zd ≤ wp) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 0) (u10 : m + 4 ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th = o + 2 * g) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf104 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ zd) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 2 ≤ h) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : m + 4 ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf105 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ wp) (u2 : 0 ≤ zd) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 2 ≤ h) (u5 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g + zd ≤ wp) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : m + 4 ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf106 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u5 : a = 1) (u6 : fw = wp + (R - g1)) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 0) (u9 : m + 4 ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  omega

private theorem transportLeaf107 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ zd) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 2 ≤ h) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : m + 4 ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf108 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H az : ℤ} (u0 : 0 ≤ zd) (u1 : 16 * az ≤ 5 * H) (u2 : 16 ≤ H) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u5 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u6 : Vv = kr - 2 * x) (u7 : a = 1) (u8 : fw = wp + (R - g1)) (u9 : g1 - H ≤ chg) (u10 : g1 = H) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : zz = 1) : False := by
  have cg35raw : 84*((-1)*a + (-1)*o + (-3)*g1 + (1)*wp + (2)*zz + (2)*e2 + (-1)*kr + (1)*loss + (5)*R + (-1)*fw + (6)*x + (-3)*sc + (-1)*H + (1)*az) ≤ (-1825:ℤ) := by linarith only [u12, u6, u5, u18, u7, u2, u20, u15, u11, u0, u4, u16, u19, u17, u9, u13, u14, u10, u8, u3]
  have cg35 : (-1)*a + (-1)*o + (-3)*g1 + (1)*wp + (2)*zz + (2)*e2 + (-1)*kr + (1)*loss + (5)*R + (-1)*fw + (6)*x + (-3)*sc + (-1)*H + (1)*az ≤ (-22:ℤ) := by
    clear * - cg35raw
    omega
  have cg36raw : 43*((-2)*a + (-1)*o + (-1)*g1 + (-1)*wp + (-1)*m + (1)*zz + (3)*e2 + (1)*th + (-1)*kr + (2)*loss + (2)*R + (2)*fw + (9)*x + (2)*Vv + (-7)*sc + (-6)*H + (12)*az) ≤ (-1556:ℤ) := by linarith only [u6, u1, u4, u3, u17, u15, u12, u10, u7, u19, u14, u20, cg35, u8, u18, u16, u0, u13, u11]
  have cg36 : (-2)*a + (-1)*o + (-1)*g1 + (-1)*wp + (-1)*m + (1)*zz + (3)*e2 + (1)*th + (-1)*kr + (2)*loss + (2)*R + (2)*fw + (9)*x + (2)*Vv + (-7)*sc + (-6)*H + (12)*az ≤ (-37:ℤ) := by
    clear * - cg36raw
    omega
  have cg37raw : 696*((-2)*g + (-6)*g1 + (-1)*zd + (-2)*m + (7)*zz + (2)*th + (2)*k + (-1)*kr + (3)*loss + (6)*R + (2)*fw + (15)*x + (-1)*sc + (-6)*H + (15)*az) ≤ (8015:ℤ) := by linarith only [u4, u5, cg36, u7, u17, u10, u15, u13, u11, u18, u8, u16, u1, u14, u6, u19, u12, u0, u9, u20]
  have cg37 : (-2)*g + (-6)*g1 + (-1)*zd + (-2)*m + (7)*zz + (2)*th + (2)*k + (-1)*kr + (3)*loss + (6)*R + (2)*fw + (15)*x + (-1)*sc + (-6)*H + (15)*az ≤ (11:ℤ) := by
    clear * - cg37raw
    omega
  linarith only [cg37, u0, u1, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u3, u4, u5, u6, u7, u8, u9]

private theorem transportLeaf109 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H az : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ zd) (u2 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u3 : 6 * H ≤ 16 * az) (u4 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u5 : Vv = kr - 2 * x) (u6 : a = 1) (u7 : fw = wp + (R - g1)) (u8 : g1 = H) (u9 : k = 2 * kr) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : m + 4 ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf110 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H az : ℤ} (u0 : 0 ≤ zd) (u1 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u2 : 6 * H ≤ 16 * az) (u3 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u4 : Vv = kr - 2 * x) (u5 : a = 1) (u6 : fw = wp + (R - g1)) (u7 : g1 - H ≤ chg) (u8 : g1 = H) (u9 : k = 2 * kr) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : m + 4 ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf111 {a h o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ th - ep - h) (u2 : 0 ≤ zd) (u3 : 2 ≤ h) (u4 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u5 : 6 * H ≤ 16 * az) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u7 : Vv = kr - 2 * x) (u8 : a = 1) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : g1 = H) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g + zd) (u20 : x = e2 + wp) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf112 {a h o g1 yd wp yy zz e2 k loss R fw x sc chg H : ℤ} (u0 : 0 ≤ o) (u1 : 0 ≤ yd) (u2 : 16 ≤ H) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 2 ≤ h) (u5 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g1 - H ≤ chg) (u9 : g1 = H) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf113 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 16 ≤ H) (u4 : 2 * ep ≤ k) (u5 : 2 ≤ h) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 - H ≤ chg) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf114 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ yd) (u2 : 16 ≤ H) (u3 : 2 * ep ≤ k) (u4 : 2 ≤ h) (u5 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : a = 1) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 - H ≤ chg) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m + 4 ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf115 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 16 ≤ H) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 2 ≤ h) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m + 4 ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf116 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 16 ≤ H) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 1) (u6 : 2 ≤ h) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m + 4 ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf117 {a h o g g1 yd zd wp yy zz e2 k loss R fw x sc chg H : ℤ} (u0 : 0 ≤ yd) (u1 : 16 ≤ H) (u2 : 18 ≤ a + zz + 4 * sc) (u3 : 2 ≤ h) (u4 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u5 : a + h = 2 * o + yy) (u6 : a = 1) (u7 : fw = wp + (R - g1)) (u8 : g + zd = g1 + yd) (u9 : g + zd ≤ wp) (u10 : g1 - H ≤ chg) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 0) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf118 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ zd) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 2 ≤ h) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : m + 4 ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf119 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc chg H : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ yd) (u2 : 0 ≤ zd) (u3 : 16 ≤ H) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 2 ≤ h) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : a = 1) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m + 4 ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf120 {a h o g1 P wp yy zz e2 k loss R fw x sc chg H : ℤ} (u0 : 0 ≤ P) (u1 : 0 ≤ o) (u2 : 16 ≤ H) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 2 * H ≤ g1) (u5 : 2 ≤ h) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf121 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ zd) (u3 : 16 ≤ H) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 2 * H ≤ g1) (u6 : 2 ≤ h) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u8 : a + h = 2 * o + yy) (u9 : a = 1) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf122 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg H : ℤ} (u0 : 0 ≤ zd) (u1 : 18 ≤ a + zz + 4 * sc) (u2 : 2 * H ≤ g1) (u3 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u4 : a = 1) (u5 : fw = wp + (R - g1)) (u6 : g1 - H ≤ chg) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th) (u9 : m + 4 ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th - m - a = 2 * R) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf123 {o g1 yd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u8 : fw = wp + (R - g1)) (u9 : g1 - H ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf124 {a h o g1 yd wp m yy zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ yd) (u3 : 16 ≤ H) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 ≤ h) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u8 : a + h = 2 * o + yy) (u9 : a = 1) (u10 : ep ≤ a + 2 * R) (u11 : fw = wp + (R - g1)) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf125 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 16 ≤ H) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 ≤ h) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : m + 4 ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf126 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 16 ≤ H) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : 2 ≤ h) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m + 4 ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf127 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 16 ≤ H) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 2 ≤ h) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m + 4 ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf128 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 16 ≤ H) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u6 : ep ≤ th - m) (u7 : fw = wp + (R - g1)) (u8 : g + zd ≤ wp) (u9 : g1 - H ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : m + 4 ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th = o + 2 * g) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf129 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc chg H : ℤ} (u0 : 0 ≤ yd) (u1 : 0 ≤ zd) (u2 : 16 ≤ H) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 2 * H ≤ g1) (u5 : 2 ≤ h) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g + zd = g1 + yd) (u10 : g + zd ≤ wp) (u11 : g1 - H ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : m + 4 ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf130 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ m) (u5 : 0 ≤ zd) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf131 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ chg) (u3 : 0 ≤ wp) (u4 : 0 ≤ zd) (u5 : 2 * ep - 2 ≤ k) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : ep - 1 ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th + 2) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf132 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ zd) (u5 : 2 * ep - 2 ≤ k) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th + 2) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - 1 - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  omega

private theorem transportLeaf133 {o g1 P wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ chg) (u4 : 0 ≤ m) (u5 : 2 * ep - 2 ≤ k) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2) (u11 : o = 2 * e2 + zz) (u12 : x = e2 + wp) (u13 : zz = 0) : False := by
  omega

private theorem transportLeaf134 {a h o g1 P wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ chg) (u4 : 0 ≤ m) (u5 : 2 * ep - 2 ≤ k) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : ep - 1 ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  omega

private theorem transportLeaf135 {o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ chg) (u4 : 0 ≤ m) (u5 : 2 * ep - 2 ≤ k) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - 1 - R - pb ≤ P) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  omega

private theorem transportLeaf136 {h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ P) (u4 : 0 ≤ chg) (u5 : 0 ≤ m) (u6 : 2 * ep - 2 ≤ k) (u7 : 2 * pb - (th - ep - h - 1) = 0) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  omega

private theorem transportLeaf137 {h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ P) (u4 : 0 ≤ chg) (u5 : 0 ≤ m) (u6 : 2 * ep - 2 ≤ k) (u7 : 2 * pb - (th - ep - h - 1) = 1) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  omega

private theorem transportLeaf138 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ m) (u3 : 0 ≤ zd) (u4 : 2 * ep - 2 ≤ k) (u5 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u6 : fw = wp + (R - g1)) (u7 : g + zd ≤ wp) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : th = o + 2 * g) (u13 : x = e2 + wp) (u14 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf139 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ chg) (u3 : 0 ≤ wp) (u4 : 0 ≤ zd) (u5 : 2 * ep - 2 ≤ k) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : ep - 1 ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf140 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ zd) (u5 : 2 * ep - 2 ≤ k) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g + zd ≤ wp) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th + 2) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th - m - 1 - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  omega

private theorem transportLeaf141 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ m) (u5 : 0 ≤ zd) (u6 : 2 * m ≤ th) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  omega

private theorem transportLeaf142 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 2 * ep - 2 ≤ k) (u4 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u5 : ep ≤ th - m) (u6 : fw = wp + (R - g1)) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th + 2) (u9 : o = 2 * e2 + zz) (u10 : th = o + 2 * g) (u11 : th ≤ 2 * m) (u12 : wp = g + zd) (u13 : x = e2 + wp) (u14 : zz = 1) : False := by
  omega

private theorem transportLeaf143 {a h o g g1 zd wp m yy zz e2 th k kr loss R fw x Vv sc chg H az : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ a) (u3 : 0 ≤ chg) (u4 : 0 ≤ g) (u5 : 0 ≤ zd) (u6 : 16 * az ≤ 5 * H) (u7 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u9 : Vv = kr - 2 * x) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g1 = H) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th + 2) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th - m - 1 - a = 2 * R) (u19 : th = o + 2 * g) (u20 : wp = g + zd) (u21 : x = e2 + wp) (u22 : yy ≤ 1) (u23 : zz = 1) : False := by
  have cg40raw : 4*((-1)*a + (-1)*zz + (-3)*sc) ≤ (29:ℤ) := by linarith only [u2, u23, u1]
  have cg40 : (-1)*a + (-1)*zz + (-3)*sc ≤ (7:ℤ) := by
    clear * - cg40raw
    omega
  have cg41raw : 4*((-1)*a + (-1)*h + (2)*o + (1)*yy + (-1)*zz + (-1)*e2 + (-1)*sc) ≤ (11:ℤ) := by linarith only [u16, u10, u23, u0, u1, u22]
  have cg41 : (-1)*a + (-1)*h + (2)*o + (1)*yy + (-1)*zz + (-1)*e2 + (-1)*sc ≤ (2:ℤ) := by
    clear * - cg41raw
    omega
  have cg48raw : 3*((-1)*a + (-1)*sc) ≤ (8:ℤ) := by linarith only [u23, u2, cg40]
  have cg48 : (-1)*a + (-1)*sc ≤ (2:ℤ) := by
    clear * - cg48raw
    omega
  have cg53raw : 2*((-1)*a + (1)*g + (-1)*zd + (1)*wp + (-1)*m + (1)*e2 + (-1)*k + (1)*kr + (-1)*R + (-1)*fw) ≤ (3:ℤ) := by linarith only [u18, u13, u20, u19, u16, u23, u15, u14, u11, cg48, u17, u5]
  have cg53 : (-1)*a + (1)*g + (-1)*zd + (1)*wp + (-1)*m + (1)*e2 + (-1)*k + (1)*kr + (-1)*R + (-1)*fw ≤ (1:ℤ) := by
    clear * - cg53raw
    omega
  linarith only [cg41, cg53, u1, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u23, u3, u4, u5, u6, u7, u8, u9]

private theorem transportLeaf144 {o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc pb chg H az : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ zd) (u2 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u3 : 6 * H ≤ 16 * az) (u4 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u5 : P = e2 + 2 * wp) (u6 : Vv = kr - 2 * x) (u7 : fw = wp + (R - g1)) (u8 : g - 1 - R - pb ≤ P) (u9 : g1 = H) (u10 : k = 2 * kr) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th + 2) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : pb = 0) (u16 : sc = k + R - g1) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf145 {a h o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ a) (u4 : 0 ≤ chg) (u5 : 0 ≤ th - ep - h - 1) (u6 : 0 ≤ zd) (u7 : 16 * az ≤ 5 * H) (u8 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u9 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u10 : Vv = kr - 2 * x) (u11 : fw = wp + (R - g1)) (u12 : g1 = H) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th + 2) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th - m - 1 - a = 2 * R) (u19 : th = o + 2 * g) (u20 : wp = g + zd) (u21 : x = e2 + wp) (u22 : zz = 1) : False := by
  have cg37raw : 3*((-8)*g1 + (7)*zz + (1)*k + (2)*loss + (8)*R + (17)*x + (-1)*ep) ≤ (-19:ℤ) := by linarith only [u5, u0, u9, u15, u2, u4]
  have cg37 : (-8)*g1 + (7)*zz + (1)*k + (2)*loss + (8)*R + (17)*x + (-1)*ep ≤ (-7:ℤ) := by
    clear * - cg37raw
    omega
  have cg39raw : 4*((-1)*a + (-1)*sc) ≤ (11:ℤ) := by linarith only [u1, u3, u22]
  have cg39 : (-1)*a + (-1)*sc ≤ (2:ℤ) := by
    clear * - cg39raw
    omega
  have cg41raw : 4*((-1)*a + (-1)*o + (-1)*g + (-1)*g1 + (1)*zd + (-1)*m + (-1)*zz + (-1)*e2 + (1)*th + (1)*kr + (1)*R + (-2)*fw + (1)*x + (1)*Vv + (-1)*sc + (-2)*az) ≤ (7:ℤ) := by linarith only [u13, u11, cg39, u2, u6, u10, u16, u17, u14, u5, u19, u20, u8, u3, u15, u0]
  have cg41 : (-1)*a + (-1)*o + (-1)*g + (-1)*g1 + (1)*zd + (-1)*m + (-1)*zz + (-1)*e2 + (1)*th + (1)*kr + (1)*R + (-2)*fw + (1)*x + (1)*Vv + (-1)*sc + (-2)*az ≤ (1:ℤ) := by
    clear * - cg41raw
    omega
  have cg42raw : 17*((-2)*a + (-1)*g + (-1)*m + (-1)*zz + (-2)*e2 + (1)*th + (-2)*R + (-1)*fw + (3)*x + (2)*Vv + (-1)*sc + (-1)*ep + (-3)*az) ≤ (43:ℤ) := by linarith only [u21, u18, u8, cg41, u2, u19, u20, u10, u11, u0, u14, cg39, u12, cg37, u16, u17, u7, u22, u6, u5, u13]
  have cg42 : (-2)*a + (-1)*g + (-1)*m + (-1)*zz + (-2)*e2 + (1)*th + (-2)*R + (-1)*fw + (3)*x + (2)*Vv + (-1)*sc + (-1)*ep + (-3)*az ≤ (2:ℤ) := by
    clear * - cg42raw
    omega
  have cg43raw : 14*((-2)*a + (2)*o + (1)*g1 + (-1)*zd + (-1)*m + (-2)*zz + (-2)*e2 + (-1)*kr + (1)*loss + (-2)*R + (2)*fw + (-2)*sc + (1)*az) ≤ (81:ℤ) := by linarith only [u13, cg42, u22, cg39, u5, u21, u18, u8, u16, u0, u11, u14, u1, u17, u6, u10, u19, u15, u20]
  have cg43 : (-2)*a + (2)*o + (1)*g1 + (-1)*zd + (-1)*m + (-2)*zz + (-2)*e2 + (-1)*kr + (1)*loss + (-2)*R + (2)*fw + (-2)*sc + (1)*az ≤ (5:ℤ) := by
    clear * - cg43raw
    omega
  have cg45raw : 3*((-2)*a + (2)*o + (1)*g1 + (-1)*m + (-3)*zz + (-3)*e2 + (1)*loss + (-1)*R + (1)*fw + (2)*x + (2)*Vv + (-3)*sc + (-1)*ep + (-3)*az) ≤ (17:ℤ) := by linarith only [u19, u15, u21, cg39, u18, u11, cg42, u2, u8, u10, u16, cg43, u14]
  have cg45 : (-2)*a + (2)*o + (1)*g1 + (-1)*m + (-3)*zz + (-3)*e2 + (1)*loss + (-1)*R + (1)*fw + (2)*x + (2)*Vv + (-3)*sc + (-1)*ep + (-3)*az ≤ (5:ℤ) := by
    clear * - cg45raw
    omega
  have cg46raw : 17*((-4)*a + (1)*o + (-1)*g + (-13)*g1 + (-1)*zd + (-2)*m + (9)*zz + (-3)*e2 + (1)*th + (1)*k + (3)*loss + (10)*R + (29)*x + (-3)*sc + (1)*chg + (-3)*H + (13)*az) ≤ (-74:ℤ) := by linarith only [u17, u9, u7, u11, u20, u14, u18, u5, u16, cg45, cg39, u21, u12, u13, u8, u19, u10, u4, u22, cg43, u0]
  have cg46 : (-4)*a + (1)*o + (-1)*g + (-13)*g1 + (-1)*zd + (-2)*m + (9)*zz + (-3)*e2 + (1)*th + (1)*k + (3)*loss + (10)*R + (29)*x + (-3)*sc + (1)*chg + (-3)*H + (13)*az ≤ (-5:ℤ) := by
    clear * - cg46raw
    omega
  have cg47raw : 2*((-2)*a + (2)*o + (2)*g + (-1)*wp + (-1)*m + (-1)*zz + (-1)*e2 + (2)*loss + (2)*fw + (2)*x + (1)*Vv + (-2)*sc + (-2)*ep + (-1)*az) ≤ (9:ℤ) := by linarith only [u17, cg45, u16, u6, u20, u2, u22, u21, u13, cg39, u11, u10, u19, u14, u15, u3]
  have cg47 : (-2)*a + (2)*o + (2)*g + (-1)*wp + (-1)*m + (-1)*zz + (-1)*e2 + (2)*loss + (2)*fw + (2)*x + (1)*Vv + (-2)*sc + (-2)*ep + (-1)*az ≤ (4:ℤ) := by
    clear * - cg47raw
    omega
  have cg48raw : 9*((-2)*a + (-1)*g + (-5)*g1 + (-2)*wp + (-1)*m + (2)*zz + (-4)*e2 + (1)*th + (1)*k + (2)*loss + (6)*R + (-1)*fw + (12)*x + (1)*Vv + (-2)*sc + (-2)*ep + (-3)*H + (8)*az) ≤ (-11:ℤ) := by linarith only [u20, u18, u13, u11, u17, u6, u10, u16, u22, cg37, cg41, u21, u8, u12, cg47, cg42, u7, u19]
  have cg48 : (-2)*a + (-1)*g + (-5)*g1 + (-2)*wp + (-1)*m + (2)*zz + (-4)*e2 + (1)*th + (1)*k + (2)*loss + (6)*R + (-1)*fw + (12)*x + (1)*Vv + (-2)*sc + (-2)*ep + (-3)*H + (8)*az ≤ (-2:ℤ) := by
    clear * - cg48raw
    omega
  have cg50raw : 3*((-2)*a + (1)*o + (-1)*g + (-1)*wp + (-1)*m + (-3)*zz + (-3)*e2 + (1)*th + (1)*k + (-1)*kr + (1)*loss + (1)*fw + (3)*x + (2)*Vv + (-3)*sc + (-1)*ep + (-2)*az) ≤ (10:ℤ) := by linarith only [u13, cg45, u11, u17, cg39, u6, u10, u16, u22, cg41, cg47, u19]
  have cg50 : (-2)*a + (1)*o + (-1)*g + (-1)*wp + (-1)*m + (-3)*zz + (-3)*e2 + (1)*th + (1)*k + (-1)*kr + (1)*loss + (1)*fw + (3)*x + (2)*Vv + (-3)*sc + (-1)*ep + (-2)*az ≤ (3:ℤ) := by
    clear * - cg50raw
    omega
  have cg51raw : 7*((-6)*a + (1)*o + (-2)*g + (-16)*g1 + (-1)*zd + (-3)*wp + (-3)*m + (10)*zz + (-8)*e2 + (2)*th + (1)*k + (5)*loss + (15)*R + (-1)*fw + (37)*x + (-4)*sc + (-2)*ep + (-10)*H + (36)*az) ≤ (-39:ℤ) := by linarith only [u13, u20, u17, cg41, u12, u16, u4, u6, u19, u18, u21, u7, cg39, u8, u11, cg48, cg46, u10, u14, u22, cg50]
  have cg51 : (-6)*a + (1)*o + (-2)*g + (-16)*g1 + (-1)*zd + (-3)*wp + (-3)*m + (10)*zz + (-8)*e2 + (2)*th + (1)*k + (5)*loss + (15)*R + (-1)*fw + (37)*x + (-4)*sc + (-2)*ep + (-10)*H + (36)*az ≤ (-6:ℤ) := by
    clear * - cg51raw
    omega
  have cg52raw : 42*((-7)*a + (3)*o + (-1)*g + (-13)*g1 + (-3)*wp + (-3)*m + (3)*zz + (-11)*e2 + (1)*k + (1)*kr + (5)*loss + (14)*R + (-1)*fw + (35)*x + (4)*Vv + (-8)*sc + (-2)*ep + (-8)*H + (23)*az) ≤ (-25:ℤ) := by linarith only [u14, u18, u17, u10, u8, u20, cg39, u0, u5, u12, u13, cg51, u21, cg41, u22, u16, u19, u11, cg45, cg50]
  have cg52 : (-7)*a + (3)*o + (-1)*g + (-13)*g1 + (-3)*wp + (-3)*m + (3)*zz + (-11)*e2 + (1)*k + (1)*kr + (5)*loss + (14)*R + (-1)*fw + (35)*x + (4)*Vv + (-8)*sc + (-2)*ep + (-8)*H + (23)*az ≤ (-1:ℤ) := by
    clear * - cg52raw
    omega
  have cg54raw : 135*((-4)*a + (3)*o + (-1)*g + (-11)*g1 + (-1)*zd + (-1)*wp + (-3)*m + (5)*zz + (-8)*e2 + (1)*th + (1)*k + (1)*kr + (5)*loss + (13)*R + (30)*x + (2)*Vv + (-5)*sc + (-2)*ep + (-4)*H + (7)*az) ≤ (-296:ℤ) := by linarith only [u20, cg50, u13, u21, u9, u15, u18, u19, u16, cg51, u12, u4, u11, cg52, u8, u22, u14, u6, u17, u10, cg45]
  have cg54 : (-4)*a + (3)*o + (-1)*g + (-11)*g1 + (-1)*zd + (-1)*wp + (-3)*m + (5)*zz + (-8)*e2 + (1)*th + (1)*k + (1)*kr + (5)*loss + (13)*R + (30)*x + (2)*Vv + (-5)*sc + (-2)*ep + (-4)*H + (7)*az ≤ (-3:ℤ) := by
    clear * - cg54raw
    omega
  have cg55raw : 7*((-4)*a + (4)*o + (1)*g + (-1)*g1 + (-1)*wp + (-1)*m + (-4)*zz + (-7)*e2 + (1)*kr + (2)*loss + (1)*R + (1)*fw + (6)*x + (2)*Vv + (-5)*sc + (-3)*ep + (-1)*H) ≤ (46:ℤ) := by linarith only [u7, u12, cg39, u17, u21, u16, u20, u11, u2, u6, cg54, u19, cg50, u10, cg45, u13]
  have cg55 : (-4)*a + (4)*o + (1)*g + (-1)*g1 + (-1)*wp + (-1)*m + (-4)*zz + (-7)*e2 + (1)*kr + (2)*loss + (1)*R + (1)*fw + (6)*x + (2)*Vv + (-5)*sc + (-3)*ep + (-1)*H ≤ (6:ℤ) := by
    clear * - cg55raw
    omega
  have cg58raw : 2*((-5)*a + (4)*o + (-3)*g + (-7)*g1 + (-2)*zd + (-1)*wp + (-5)*m + (1)*zz + (-9)*e2 + (3)*th + (2)*k + (-1)*kr + (6)*loss + (8)*R + (3)*fw + (24)*x + (3)*Vv + (-6)*sc + (-2)*ep + (-7)*H + (15)*az) ≤ (5:ℤ) := by linarith only [u22, cg39, u8, u18, u16, cg41, u13, cg54, u21, u15, u20, u10, u14, u11, cg50, u7, u19, u6, u12]
  have cg58 : (-5)*a + (4)*o + (-3)*g + (-7)*g1 + (-2)*zd + (-1)*wp + (-5)*m + (1)*zz + (-9)*e2 + (3)*th + (2)*k + (-1)*kr + (6)*loss + (8)*R + (3)*fw + (24)*x + (3)*Vv + (-6)*sc + (-2)*ep + (-7)*H + (15)*az ≤ (2:ℤ) := by
    clear * - cg58raw
    omega
  have cg59raw : 8*((-4)*a + (3)*o + (-2)*g + (-1)*g1 + (-2)*zd + (-3)*m + (-2)*zz + (-4)*e2 + (1)*th + (1)*k + (4)*loss + (2)*R + (4)*fw + (6)*x + (1)*Vv + (-6)*sc + (-1)*ep + (-2)*H + (3)*az) ≤ (71:ℤ) := by linarith only [u22, u15, u11, u18, u20, u12, u14, u6, cg43, u19, u16, u17, u13, u10, cg39, cg45, u21, cg58]
  have cg59 : (-4)*a + (3)*o + (-2)*g + (-1)*g1 + (-2)*zd + (-3)*m + (-2)*zz + (-4)*e2 + (1)*th + (1)*k + (4)*loss + (2)*R + (4)*fw + (6)*x + (1)*Vv + (-6)*sc + (-1)*ep + (-2)*H + (3)*az ≤ (8:ℤ) := by
    clear * - cg59raw
    omega
  have cg60raw : 71*((-6)*a + (4)*o + (-3)*g + (-7)*g1 + (-2)*zd + (-3)*m + (-1)*zz + (-9)*e2 + (2)*th + (1)*k + (-1)*kr + (5)*loss + (7)*R + (2)*fw + (23)*x + (4)*Vv + (-7)*sc + (-3)*ep + (-5)*H + (11)*az) ≤ (302:ℤ) := by linarith only [u14, u11, u22, u19, u7, u13, u18, u12, u17, u8, u6, u16, u20, u21, cg39, u4, u9, cg59, u10, cg58, cg55]
  have cg60 : (-6)*a + (4)*o + (-3)*g + (-7)*g1 + (-2)*zd + (-3)*m + (-1)*zz + (-9)*e2 + (2)*th + (1)*k + (-1)*kr + (5)*loss + (7)*R + (2)*fw + (23)*x + (4)*Vv + (-7)*sc + (-3)*ep + (-5)*H + (11)*az ≤ (4:ℤ) := by
    clear * - cg60raw
    omega
  have cg61raw : 50*((-8)*a + (6)*o + (-3)*g + (-26)*g1 + (-4)*zd + (-1)*wp + (-6)*m + (17)*zz + (-10)*e2 + (3)*th + (5)*k + (-1)*kr + (12)*loss + (27)*R + (6)*fw + (62)*x + (1)*Vv + (-9)*sc + (-3)*ep + (1)*chg + (-9)*H + (24)*az) ≤ (-457:ℤ) := by linarith only [u7, cg39, u13, u8, u18, u11, cg60, u21, u12, u17, u14, u10, cg58, u16, u20, u4, cg59, u9, u6, u19]
  have cg61 : (-8)*a + (6)*o + (-3)*g + (-26)*g1 + (-4)*zd + (-1)*wp + (-6)*m + (17)*zz + (-10)*e2 + (3)*th + (5)*k + (-1)*kr + (12)*loss + (27)*R + (6)*fw + (62)*x + (1)*Vv + (-9)*sc + (-3)*ep + (1)*chg + (-9)*H + (24)*az ≤ (-10:ℤ) := by
    clear * - cg61raw
    omega
  have cg62raw : 5*((-6)*a + (5)*o + (-4)*g + (-9)*g1 + (-4)*zd + (-4)*m + (1)*zz + (-10)*e2 + (2)*th + (3)*k + (-2)*kr + (7)*loss + (11)*R + (4)*fw + (25)*x + (2)*Vv + (-8)*sc + (-3)*ep + (-7)*H + (18)*az) ≤ (16:ℤ) := by linarith only [cg39, u13, u8, u18, u11, cg60, u12, u17, u14, u10, cg58, u16, u20, u6, u19]
  have cg62 : (-6)*a + (5)*o + (-4)*g + (-9)*g1 + (-4)*zd + (-4)*m + (1)*zz + (-10)*e2 + (2)*th + (3)*k + (-2)*kr + (7)*loss + (11)*R + (4)*fw + (25)*x + (2)*Vv + (-8)*sc + (-3)*ep + (-7)*H + (18)*az ≤ (3:ℤ) := by
    clear * - cg62raw
    omega
  have cg63raw : 12*((-11)*a + (9)*o + (-4)*g + (-18)*g1 + (-7)*zd + (1)*wp + (-7)*m + (8)*zz + (-13)*e2 + (3)*th + (4)*k + (-1)*kr + (12)*loss + (18)*R + (8)*fw + (42)*x + (-12)*sc + (-4)*ep + (-8)*H + (24)*az) ≤ (59:ℤ) := by linarith only [u11, u21, u4, u22, u20, u19, cg61, cg59, u6, u12, u10, u16, u14, u17, u8, u18, cg39, cg55, cg62]
  have cg63 : (-11)*a + (9)*o + (-4)*g + (-18)*g1 + (-7)*zd + (1)*wp + (-7)*m + (8)*zz + (-13)*e2 + (3)*th + (4)*k + (-1)*kr + (12)*loss + (18)*R + (8)*fw + (42)*x + (-12)*sc + (-4)*ep + (-8)*H + (24)*az ≤ (4:ℤ) := by
    clear * - cg63raw
    omega
  have cg65raw : 3*((-5)*a + (4)*o + (-2)*g + (-6)*g1 + (-4)*zd + (1)*wp + (-3)*m + (1)*zz + (-6)*e2 + (1)*k + (-1)*kr + (5)*loss + (7)*R + (3)*fw + (19)*x + (2)*Vv + (-6)*sc + (-1)*ep + (-5)*H + (13)*az) ≤ (11:ℤ) := by linarith only [cg39, u10, u18, u11, u21, u14, u8, u17, cg59, u19, cg63, u0, u5, u22, u20, u6, u7]
  have cg65 : (-5)*a + (4)*o + (-2)*g + (-6)*g1 + (-4)*zd + (1)*wp + (-3)*m + (1)*zz + (-6)*e2 + (1)*k + (-1)*kr + (5)*loss + (7)*R + (3)*fw + (19)*x + (2)*Vv + (-6)*sc + (-1)*ep + (-5)*H + (13)*az ≤ (3:ℤ) := by
    clear * - cg65raw
    omega
  have cg66raw : 152*((-11)*a + (8)*o + (-6)*g + (-19)*g1 + (-8)*zd + (2)*wp + (-7)*m + (9)*zz + (-11)*e2 + (3)*th + (5)*k + (-1)*kr + (13)*loss + (21)*R + (9)*fw + (46)*x + (2)*Vv + (-15)*sc + (-4)*ep + (-9)*H + (23)*az) ≤ (1001:ℤ) := by linarith only [u14, u8, u21, cg63, u6, u20, u19, u13, u11, u12, u7, u9, u18, u4, cg59, u15, u22, u17, u16, u10, u1]
  have cg66 : (-11)*a + (8)*o + (-6)*g + (-19)*g1 + (-8)*zd + (2)*wp + (-7)*m + (9)*zz + (-11)*e2 + (3)*th + (5)*k + (-1)*kr + (13)*loss + (21)*R + (9)*fw + (46)*x + (2)*Vv + (-15)*sc + (-4)*ep + (-9)*H + (23)*az ≤ (6:ℤ) := by
    clear * - cg66raw
    omega
  have cg68raw : 3*((-8)*a + (4)*o + (-4)*g + (-9)*g1 + (-6)*zd + (3)*wp + (-4)*m + (4)*zz + (-5)*e2 + (1)*th + (2)*k + (-1)*kr + (7)*loss + (11)*R + (4)*fw + (21)*x + (-12)*sc + (-2)*ep + (-7)*H + (21)*az) ≤ (47:ℤ) := by linarith only [u10, cg66, u18, u7, u8, u17, u20, u11, u14, cg65, u1, u22, u21, cg39, cg59, u16]
  have cg68 : (-8)*a + (4)*o + (-4)*g + (-9)*g1 + (-6)*zd + (3)*wp + (-4)*m + (4)*zz + (-5)*e2 + (1)*th + (2)*k + (-1)*kr + (7)*loss + (11)*R + (4)*fw + (21)*x + (-12)*sc + (-2)*ep + (-7)*H + (21)*az ≤ (15:ℤ) := by
    clear * - cg68raw
    omega
  have cg70raw : 2*((-1)*o + (-1)*g + (1)*m + (1)*e2 + (1)*R + (-2)*sc + (-1)*ep) ≤ (9:ℤ) := by linarith only [u18, u1, u16, u19, u2]
  have cg70 : (-1)*o + (-1)*g + (1)*m + (1)*e2 + (1)*R + (-2)*sc + (-1)*ep ≤ (4:ℤ) := by
    clear * - cg70raw
    omega
  have cg72raw : 8*((-3)*a + (3)*o + (-1)*g + (-3)*g1 + (-2)*zd + (-3)*m + (1)*zz + (-5)*e2 + (1)*th + (1)*k + (-2)*kr + (4)*loss + (5)*R + (2)*fw + (11)*x + (-3)*sc + (-1)*ep + (-4)*H + (10)*az) ≤ (29:ℤ) := by linarith only [u19, u17, u21, cg63, u15, u14, u16, u12, u11, u13, cg39, u22, u20, u6, u7, u18]
  have cg72 : (-3)*a + (3)*o + (-1)*g + (-3)*g1 + (-2)*zd + (-3)*m + (1)*zz + (-5)*e2 + (1)*th + (1)*k + (-2)*kr + (4)*loss + (5)*R + (2)*fw + (11)*x + (-3)*sc + (-1)*ep + (-4)*H + (10)*az ≤ (3:ℤ) := by
    clear * - cg72raw
    omega
  have cg73raw : 259*((-13)*a + (8)*o + (-6)*g + (-16)*g1 + (-10)*zd + (5)*wp + (-7)*m + (6)*zz + (-11)*e2 + (1)*th + (2)*k + (-2)*kr + (12)*loss + (19)*R + (6)*fw + (46)*x + (5)*Vv + (-18)*sc + (-3)*ep + (-12)*H + (32)*az) ≤ (4853:ℤ) := by linarith only [u14, u12, u10, cg65, u11, u13, u4, u22, u20, cg39, u18, u21, u17, u16, u8, u19, cg72, u7, u9, cg68, u6]
  have cg73 : (-13)*a + (8)*o + (-6)*g + (-16)*g1 + (-10)*zd + (5)*wp + (-7)*m + (6)*zz + (-11)*e2 + (1)*th + (2)*k + (-2)*kr + (12)*loss + (19)*R + (6)*fw + (46)*x + (5)*Vv + (-18)*sc + (-3)*ep + (-12)*H + (32)*az ≤ (18:ℤ) := by
    clear * - cg73raw
    omega
  have cg75raw : 2*((-7)*a + (3)*o + (-4)*g + (-8)*g1 + (-5)*zd + (2)*wp + (-3)*m + (4)*zz + (-5)*e2 + (1)*th + (1)*k + (-1)*kr + (6)*loss + (10)*R + (3)*fw + (21)*x + (1)*Vv + (-10)*sc + (-2)*ep + (-6)*H + (18)*az) ≤ (25:ℤ) := by linarith only [u22, u8, u19, cg70, u20, cg39, cg73]
  have cg75 : (-7)*a + (3)*o + (-4)*g + (-8)*g1 + (-5)*zd + (2)*wp + (-3)*m + (4)*zz + (-5)*e2 + (1)*th + (1)*k + (-1)*kr + (6)*loss + (10)*R + (3)*fw + (21)*x + (1)*Vv + (-10)*sc + (-2)*ep + (-6)*H + (18)*az ≤ (12:ℤ) := by
    clear * - cg75raw
    omega
  have cg76raw : 156*((-13)*a + (7)*o + (-8)*g + (-25)*g1 + (-11)*zd + (4)*wp + (-10)*m + (13)*zz + (-13)*e2 + (3)*th + (4)*k + (-5)*kr + (15)*loss + (28)*R + (5)*fw + (71)*x + (6)*Vv + (-16)*sc + (-3)*ep + (-14)*H + (36)*az) ≤ (911:ℤ) := by linarith only [u7, cg65, u20, u17, u12, u21, u11, u4, u18, u10, u16, u13, u15, u14, u8, u6, u9, u22, cg73, u19, cg72]
  have cg76 : (-13)*a + (7)*o + (-8)*g + (-25)*g1 + (-11)*zd + (4)*wp + (-10)*m + (13)*zz + (-13)*e2 + (3)*th + (4)*k + (-5)*kr + (15)*loss + (28)*R + (5)*fw + (71)*x + (6)*Vv + (-16)*sc + (-3)*ep + (-14)*H + (36)*az ≤ (5:ℤ) := by
    clear * - cg76raw
    omega
  have cg77raw : 39*((-9)*a + (4)*o + (-6)*g + (-26)*g1 + (-7)*zd + (4)*wp + (-7)*m + (17)*zz + (-7)*e2 + (3)*th + (3)*k + (-3)*kr + (12)*loss + (27)*R + (3)*fw + (67)*x + (5)*Vv + (-11)*sc + (-2)*ep + (1)*chg + (-8)*H + (19)*az) ≤ (-46:ℤ) := by linarith only [cg65, u20, u17, u12, u21, u11, u4, u18, u10, u16, u13, u15, u14, u8, u6, u9, u22, cg73, u19, cg72]
  have cg77 : (-9)*a + (4)*o + (-6)*g + (-26)*g1 + (-7)*zd + (4)*wp + (-7)*m + (17)*zz + (-7)*e2 + (3)*th + (3)*k + (-3)*kr + (12)*loss + (27)*R + (3)*fw + (67)*x + (5)*Vv + (-11)*sc + (-2)*ep + (1)*chg + (-8)*H + (19)*az ≤ (-2:ℤ) := by
    clear * - cg77raw
    omega
  have cg78raw : 53*((-8)*a + (4)*o + (-7)*g + (-25)*g1 + (-7)*zd + (4)*wp + (-6)*m + (15)*zz + (-7)*e2 + (3)*th + (3)*k + (-3)*kr + (12)*loss + (27)*R + (4)*fw + (62)*x + (5)*Vv + (-11)*sc + (-2)*ep + (-11)*H + (31)*az) ≤ (-82:ℤ) := by linarith only [u13, cg39, u8, u18, cg75, u6, cg76, cg77, u21, u14, u17, u4, u19, u7, u12, cg72, u16, u20, u22, u11]
  have cg78 : (-8)*a + (4)*o + (-7)*g + (-25)*g1 + (-7)*zd + (4)*wp + (-6)*m + (15)*zz + (-7)*e2 + (3)*th + (3)*k + (-3)*kr + (12)*loss + (27)*R + (4)*fw + (62)*x + (5)*Vv + (-11)*sc + (-2)*ep + (-11)*H + (31)*az ≤ (-2:ℤ) := by
    clear * - cg78raw
    omega
  have cg79raw : 46*((-18)*a + (10)*o + (-10)*g + (-32)*g1 + (-15)*zd + (7)*wp + (-12)*m + (16)*zz + (-15)*e2 + (3)*th + (5)*k + (-4)*kr + (20)*loss + (38)*R + (8)*fw + (84)*x + (7)*Vv + (-26)*sc + (-4)*ep + (-23)*H + (64)*az) ≤ (839:ℤ) := by linarith only [u19, u0, u12, u14, u18, u11, u6, u13, u20, u16, cg78, u21, u10, u8, u22, cg39, cg73, u15, u17, u7, u5]
  have cg79 : (-18)*a + (10)*o + (-10)*g + (-32)*g1 + (-15)*zd + (7)*wp + (-12)*m + (16)*zz + (-15)*e2 + (3)*th + (5)*k + (-4)*kr + (20)*loss + (38)*R + (8)*fw + (84)*x + (7)*Vv + (-26)*sc + (-4)*ep + (-23)*H + (64)*az ≤ (18:ℤ) := by
    clear * - cg79raw
    omega
  have cg80raw : 2*((-5)*a + (1)*o + (-2)*g + (-5)*g1 + (-3)*zd + (1)*wp + (-2)*m + (2)*zz + (-2)*e2 + (1)*th + (1)*k + (-1)*kr + (3)*loss + (5)*R + (1)*fw + (12)*x + (1)*Vv + (-8)*sc + (-1)*ep + (-3)*H + (9)*az) ≤ (25:ℤ) := by linarith only [u16, cg75, u10, u18, u6, cg39, u11, u21, u17, u1]
  have cg80 : (-5)*a + (1)*o + (-2)*g + (-5)*g1 + (-3)*zd + (1)*wp + (-2)*m + (2)*zz + (-2)*e2 + (1)*th + (1)*k + (-1)*kr + (3)*loss + (5)*R + (1)*fw + (12)*x + (1)*Vv + (-8)*sc + (-1)*ep + (-3)*H + (9)*az ≤ (12:ℤ) := by
    clear * - cg80raw
    omega
  have cg81raw : 4*((-14)*a + (8)*o + (-9)*g + (-31)*g1 + (-11)*zd + (5)*wp + (-10)*m + (16)*zz + (-13)*e2 + (4)*th + (4)*k + (-4)*kr + (17)*loss + (33)*R + (7)*fw + (84)*x + (9)*Vv + (-19)*sc + (-3)*ep + (-21)*H + (58)*az) ≤ (23:ℤ) := by linarith only [u21, cg39, u19, u8, u7, u16, u22, u20, u11, u5, u18, cg72, cg79, u6, u12, u0, u17, cg78]
  have cg81 : (-14)*a + (8)*o + (-9)*g + (-31)*g1 + (-11)*zd + (5)*wp + (-10)*m + (16)*zz + (-13)*e2 + (4)*th + (4)*k + (-4)*kr + (17)*loss + (33)*R + (7)*fw + (84)*x + (9)*Vv + (-19)*sc + (-3)*ep + (-21)*H + (58)*az ≤ (5:ℤ) := by
    clear * - cg81raw
    omega
  have cg83raw : 3*((-18)*a + (11)*o + (-8)*g + (-30)*g1 + (-14)*zd + (5)*wp + (-12)*m + (16)*zz + (-15)*e2 + (4)*th + (4)*k + (-6)*kr + (20)*loss + (33)*R + (10)*fw + (82)*x + (6)*Vv + (-23)*sc + (-4)*ep + (-22)*H + (64)*az) ≤ (53:ℤ) := by linarith only [u6, u17, cg39, cg72, u11, u12, u21, cg80, u10, u14, u15, u19, u8, cg81, u20, u16]
  have cg83 : (-18)*a + (11)*o + (-8)*g + (-30)*g1 + (-14)*zd + (5)*wp + (-12)*m + (16)*zz + (-15)*e2 + (4)*th + (4)*k + (-6)*kr + (20)*loss + (33)*R + (10)*fw + (82)*x + (6)*Vv + (-23)*sc + (-4)*ep + (-22)*H + (64)*az ≤ (17:ℤ) := by
    clear * - cg83raw
    omega
  have cg85raw : 4*((-5)*a + (3)*o + (-2)*g + (-27)*g1 + (-4)*zd + (1)*wp + (-3)*m + (19)*zz + (-4)*e2 + (1)*th + (4)*k + (-2)*kr + (9)*loss + (27)*R + (3)*fw + (60)*x + (2)*Vv + (-7)*sc + (-1)*ep + (1)*chg + (-6)*H + (20)*az) ≤ (-45:ℤ) := by linarith only [u21, u22, u7, u14, u10, u4, u6, u9, cg39, u12, u17, cg83]
  have cg85 : (-5)*a + (3)*o + (-2)*g + (-27)*g1 + (-4)*zd + (1)*wp + (-3)*m + (19)*zz + (-4)*e2 + (1)*th + (4)*k + (-2)*kr + (9)*loss + (27)*R + (3)*fw + (60)*x + (2)*Vv + (-7)*sc + (-1)*ep + (1)*chg + (-6)*H + (20)*az ≤ (-12:ℤ) := by
    clear * - cg85raw
    omega
  have cg86raw : 154*((-14)*a + (8)*o + (-10)*g + (-29)*g1 + (-11)*zd + (4)*wp + (-10)*m + (15)*zz + (-16)*e2 + (4)*th + (5)*k + (-6)*kr + (17)*loss + (34)*R + (6)*fw + (79)*x + (7)*Vv + (-19)*sc + (-3)*ep + (-21)*H + (57)*az) ≤ (1217:ℤ) := by linarith only [u20, u17, cg72, u14, u21, u19, u11, u13, cg39, cg81, u22, u18, u5, u4, u16, u0, u10, u12, u7, u8, u6, cg85]
  have cg86 : (-14)*a + (8)*o + (-10)*g + (-29)*g1 + (-11)*zd + (4)*wp + (-10)*m + (15)*zz + (-16)*e2 + (4)*th + (5)*k + (-6)*kr + (17)*loss + (34)*R + (6)*fw + (79)*x + (7)*Vv + (-19)*sc + (-3)*ep + (-21)*H + (57)*az ≤ (7:ℤ) := by
    clear * - cg86raw
    omega
  have cg87raw : 6*((-10)*a + (7)*o + (-2)*g + (-19)*g1 + (-7)*zd + (2)*wp + (-7)*m + (11)*zz + (-9)*e2 + (2)*th + (3)*k + (-2)*kr + (11)*loss + (20)*R + (5)*fw + (46)*x + (1)*Vv + (-12)*sc + (-2)*ep + (-14)*H + (42)*az) ≤ (35:ℤ) := by linarith only [u15, u21, u22, u18, u14, u6, u13, u19, u17, u10, cg83, u4, u12, u16, cg86, u11, u20, cg39, u7, u8, cg85]
  have cg87 : (-10)*a + (7)*o + (-2)*g + (-19)*g1 + (-7)*zd + (2)*wp + (-7)*m + (11)*zz + (-9)*e2 + (2)*th + (3)*k + (-2)*kr + (11)*loss + (20)*R + (5)*fw + (46)*x + (1)*Vv + (-12)*sc + (-2)*ep + (-14)*H + (42)*az ≤ (5:ℤ) := by
    clear * - cg87raw
    omega
  have cg88raw : 12*((-7)*a + (2)*o + (-3)*g + (-22)*g1 + (-3)*zd + (1)*wp + (-5)*m + (14)*zz + (-4)*e2 + (3)*th + (5)*k + (-3)*kr + (8)*loss + (21)*R + (2)*fw + (49)*x + (3)*Vv + (-9)*sc + (-1)*ep + (-8)*H + (23)*az) ≤ (-43:ℤ) := by linarith only [u16, u10, u19, u20, u21, u4, u13, u11, u18, cg85, cg39, u6, u7, u14, u8, cg87, u15, u22, u3, u17]
  have cg88 : (-7)*a + (2)*o + (-3)*g + (-22)*g1 + (-3)*zd + (1)*wp + (-5)*m + (14)*zz + (-4)*e2 + (3)*th + (5)*k + (-3)*kr + (8)*loss + (21)*R + (2)*fw + (49)*x + (3)*Vv + (-9)*sc + (-1)*ep + (-8)*H + (23)*az ≤ (-4:ℤ) := by
    clear * - cg88raw
    omega
  have cg90raw : 8*((-11)*a + (7)*o + (-3)*g + (-24)*g1 + (-8)*zd + (2)*wp + (-7)*m + (15)*zz + (-8)*e2 + (2)*th + (4)*k + (-3)*kr + (13)*loss + (26)*R + (7)*fw + (60)*x + (3)*Vv + (-14)*sc + (-2)*ep + (-17)*H + (51)*az) ≤ (19:ℤ) := by linarith only [u21, u11, u18, u13, u19, u6, u16, u15, u17, u14, u10, u20, cg88, cg87, u7, cg39, u22]
  have cg90 : (-11)*a + (7)*o + (-3)*g + (-24)*g1 + (-8)*zd + (2)*wp + (-7)*m + (15)*zz + (-8)*e2 + (2)*th + (4)*k + (-3)*kr + (13)*loss + (26)*R + (7)*fw + (60)*x + (3)*Vv + (-14)*sc + (-2)*ep + (-17)*H + (51)*az ≤ (2:ℤ) := by
    clear * - cg90raw
    omega
  have cg91raw : 4*((-5)*a + (4)*o + (-9)*g1 + (-4)*zd + (1)*wp + (-5)*m + (6)*zz + (-3)*e2 + (1)*th + (1)*k + (-1)*kr + (7)*loss + (10)*R + (4)*fw + (24)*x + (1)*Vv + (-6)*sc + (-1)*ep + (-7)*H + (21)*az) ≤ (17:ℤ) := by linarith only [u11, u18, u13, u19, u6, u16, u15, u17, u14, u10, u20, cg87, cg39, u22]
  have cg91 : (-5)*a + (4)*o + (-9)*g1 + (-4)*zd + (1)*wp + (-5)*m + (6)*zz + (-3)*e2 + (1)*th + (1)*k + (-1)*kr + (7)*loss + (10)*R + (4)*fw + (24)*x + (1)*Vv + (-6)*sc + (-1)*ep + (-7)*H + (21)*az ≤ (4:ℤ) := by
    clear * - cg91raw
    omega
  have cg92raw : 8*((-10)*a + (4)*o + (-3)*g + (-24)*g1 + (-7)*zd + (2)*wp + (-8)*m + (17)*zz + (-5)*e2 + (2)*th + (5)*k + (-4)*kr + (12)*loss + (26)*R + (4)*fw + (56)*x + (2)*Vv + (-13)*sc + (-1)*ep + (-16)*H + (49)*az) ≤ (29:ℤ) := by linarith only [u20, cg91, u18, u8, u7, u11, u21, u10, u22, u14, u13, u16, cg39, cg90, u17, u0, u19, u15, cg88, u5]
  have cg92 : (-10)*a + (4)*o + (-3)*g + (-24)*g1 + (-7)*zd + (2)*wp + (-8)*m + (17)*zz + (-5)*e2 + (2)*th + (5)*k + (-4)*kr + (12)*loss + (26)*R + (4)*fw + (56)*x + (2)*Vv + (-13)*sc + (-1)*ep + (-16)*H + (49)*az ≤ (3:ℤ) := by
    clear * - cg92raw
    omega
  have cg93raw : 65*((-20)*a + (9)*o + (-5)*g + (-64)*g1 + (-14)*zd + (4)*wp + (-14)*m + (47)*zz + (-9)*e2 + (5)*th + (10)*k + (-4)*kr + (26)*loss + (64)*R + (10)*fw + (143)*x + (3)*Vv + (-24)*sc + (-3)*ep + (1)*chg + (-26)*H + (83)*az) ≤ (-803:ℤ) := by linarith only [u22, cg92, u17, u10, u13, u8, u11, u21, u18, cg90, u14, u6, cg39, u12, u20, u16, cg91, u4, u19, u9, cg88]
  have cg93 : (-20)*a + (9)*o + (-5)*g + (-64)*g1 + (-14)*zd + (4)*wp + (-14)*m + (47)*zz + (-9)*e2 + (5)*th + (10)*k + (-4)*kr + (26)*loss + (64)*R + (10)*fw + (143)*x + (3)*Vv + (-24)*sc + (-3)*ep + (1)*chg + (-26)*H + (83)*az ≤ (-13:ℤ) := by
    clear * - cg93raw
    omega
  have cg94raw : 8*((-6)*a + (6)*o + (-18)*g1 + (-6)*zd + (2)*wp + (-6)*m + (12)*zz + (-4)*e2 + (1)*th + (4)*k + (-3)*kr + (10)*loss + (19)*R + (6)*fw + (41)*x + (1)*Vv + (-8)*sc + (-1)*ep + (-12)*H + (38)*az) ≤ (-9:ℤ) := by linarith only [cg39, u6, u17, u14, u18, u7, cg93, u19, u15, u11, u16, u22, u13, u21, u4, u20, cg91]
  have cg94 : (-6)*a + (6)*o + (-18)*g1 + (-6)*zd + (2)*wp + (-6)*m + (12)*zz + (-4)*e2 + (1)*th + (4)*k + (-3)*kr + (10)*loss + (19)*R + (6)*fw + (41)*x + (1)*Vv + (-8)*sc + (-1)*ep + (-12)*H + (38)*az ≤ (-2:ℤ) := by
    clear * - cg94raw
    omega
  have cg96raw : 2*((1)*o + (1)*g + (-1)*zd + (1)*e2 + (-1)*th + (1)*kr + (1)*loss + (1)*R + (2)*fw + (-2)*sc) ≤ (7:ℤ) := by linarith only [cg39, u17, u6, u18, u19, u1, u15, u16, u20, u13, u14, u22, u11]
  have cg96 : (1)*o + (1)*g + (-1)*zd + (1)*e2 + (-1)*th + (1)*kr + (1)*loss + (1)*R + (2)*fw + (-2)*sc ≤ (3:ℤ) := by
    clear * - cg96raw
    omega
  have cg97raw : 19*((-6)*a + (7)*o + (-1)*g + (-40)*g1 + (-8)*zd + (3)*wp + (-6)*m + (31)*zz + (-5)*e2 + (6)*k + (-1)*kr + (15)*loss + (41)*R + (7)*fw + (85)*x + (-9)*sc + (1)*chg + (-15)*H + (50)*az) ≤ (-333:ℤ) := by linarith only [u14, u11, u5, u16, u17, u13, cg96, u21, u10, u19, cg94, u8, u22, u4, u12, u6, u18, u20, u0, u9, u7]
  have cg97 : (-6)*a + (7)*o + (-1)*g + (-40)*g1 + (-8)*zd + (3)*wp + (-6)*m + (31)*zz + (-5)*e2 + (6)*k + (-1)*kr + (15)*loss + (41)*R + (7)*fw + (85)*x + (-9)*sc + (1)*chg + (-15)*H + (50)*az ≤ (-18:ℤ) := by
    clear * - cg97raw
    omega
  have cg98raw : 2*((-1)*g + (-8)*g1 + (-2)*zd + (6)*zz + (1)*k + (1)*kr + (2)*loss + (8)*R + (1)*fw + (14)*x + (-2)*sc + (-3)*H + (13)*az) ≤ (-5:ℤ) := by linarith only [u11, u17, u13, cg96, u21, u10, u19, u8, u22, u4, u12, u6, u20, u9, u7]
  have cg98 : (-1)*g + (-8)*g1 + (-2)*zd + (6)*zz + (1)*k + (1)*kr + (2)*loss + (8)*R + (1)*fw + (14)*x + (-2)*sc + (-3)*H + (13)*az ≤ (-3:ℤ) := by
    clear * - cg98raw
    omega
  linarith only [cg39, cg97, cg98, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u4, u6, u7, u8]

private theorem transportLeaf146 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ chg) (u4 : 2 * pb - (th - ep - h - 1) = 0) (u5 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u6 : 6 * H ≤ 16 * az) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : Vv = kr - 2 * x) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = H) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th + 2) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th - m - 1 - a = 2 * R) (u19 : th = o + 2 * g) (u20 : wp = g + zd) (u21 : x = e2 + wp) (u22 : zd = 0) (u23 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23]

private theorem transportLeaf147 {h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ chg) (u3 : 0 ≤ th - ep - h - 1) (u4 : 0 ≤ zd) (u5 : 2 * pb - (th - ep - h - 1) = 1) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : 6 * H ≤ 16 * az) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : Vv = kr - 2 * x) (u11 : fw = wp + (R - g1)) (u12 : g - 1 - R - pb ≤ P) (u13 : g1 = H) (u14 : k = 2 * kr) (u15 : loss = -(o + 2 * fw)) (u16 : loss ≤ 2 * m - th + 2) (u17 : o = 2 * e2 + zz) (u18 : sc = k + R - g1) (u19 : th = o + 2 * g) (u20 : wp = g + zd) (u21 : x = e2 + wp) : False := by
  omega

private theorem transportLeaf148 {a h o g1 yd wp yy zz e2 k loss R fw x sc chg H : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ a) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g1 = H) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf149 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 2 * ep - 2 ≤ k) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u8 : a + h = 2 * o + yy) (u9 : ep - 1 ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf150 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 2 * ep - 2 ≤ k) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf151 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ a) (u4 : 0 ≤ chg) (u5 : 0 ≤ m) (u6 : 0 ≤ yd) (u7 : 16 ≤ H) (u8 : 2 * pb - (th - ep - h - 1) = 0) (u9 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u10 : P = e2 + 2 * wp) (u11 : a + h = 2 * o + yy) (u12 : fw = wp + (R - g1)) (u13 : g - 1 - R - pb ≤ P) (u14 : g1 = H) (u15 : loss = -(o + 2 * fw)) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf152 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ a) (u4 : 0 ≤ chg) (u5 : 0 ≤ m) (u6 : 0 ≤ yd) (u7 : 16 ≤ H) (u8 : 2 * pb - (th - ep - h - 1) = 1) (u9 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u10 : P = e2 + 2 * wp) (u11 : a + h = 2 * o + yy) (u12 : fw = wp + (R - g1)) (u13 : g - 1 - R - pb ≤ P) (u14 : g1 = H) (u15 : loss = -(o + 2 * fw)) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf153 {a h o g g1 yd zd wp yy zz e2 k loss R fw x sc chg H : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ a) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g + zd = g1 + yd) (u10 : g + zd ≤ wp) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf154 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ a) (u4 : 0 ≤ chg) (u5 : 0 ≤ yd) (u6 : 0 ≤ zd) (u7 : 16 ≤ H) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u9 : a + h = 2 * o + yy) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g + zd = g1 + yd) (u13 : g + zd ≤ wp) (u14 : g1 = H) (u15 : loss = -(o + 2 * fw)) (u16 : loss ≤ 2 * m - th + 2) (u17 : o = 2 * e2 + zz) (u18 : sc = k + R - g1) (u19 : th = o + 2 * g) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf155 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 0 ≤ zd) (u6 : 16 ≤ H) (u7 : 2 * ep - 2 ≤ k) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf156 {o g g1 zd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ g) (u3 : 0 ≤ m) (u4 : 0 ≤ zd) (u5 : 16 ≤ H) (u6 : 2 * H ≤ g1) (u7 : 2 * ep - 2 ≤ k) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2) (u13 : o = 2 * e2 + zz) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf157 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ a) (u4 : 0 ≤ g) (u5 : 0 ≤ zd) (u6 : 16 ≤ H) (u7 : 2 * H ≤ g1) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u9 : a + h = 2 * o + yy) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf158 {a o g g1 zd P wp m zz e2 th k kr loss R fw x sc pb chg H : ℤ} (u0 : -10 ≤ a + zz + 4 * sc) (u1 : 0 ≤ zd) (u2 : 2 * H ≤ g1) (u3 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u4 : P = e2 + 2 * wp) (u5 : fw = wp + (R - g1)) (u6 : g - 1 - R - pb ≤ P) (u7 : g1 - H ≤ chg) (u8 : k = 2 * kr) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th + 2) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : pb = 0) (u14 : sc = k + R - g1) (u15 : th - m - 1 - a = 2 * R) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  have cg32raw : 8*((1)*o + (2)*g + (-1)*P + (1)*wp + (-1)*m + (1)*e2 + (-1)*th + (1)*k + (-1)*kr + (1)*loss + (1)*fw + (-1)*sc) ≤ (23:ℤ) := by linarith only [u15, u16, u0, u11, u5, u8, u13, u4, u9, u14, u6, u12, u10]
  have cg32 : (1)*o + (2)*g + (-1)*P + (1)*wp + (-1)*m + (1)*e2 + (-1)*th + (1)*k + (-1)*kr + (1)*loss + (1)*fw + (-1)*sc ≤ (2:ℤ) := by
    clear * - cg32raw
    omega
  linarith only [cg32, u1, u10, u11, u12, u13, u14, u16, u17, u18, u19, u2, u3, u4, u5, u6, u7, u8, u9]

private theorem transportLeaf159 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x sc ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ th - ep - h - 1) (u4 : 0 ≤ zd) (u5 : 2 * H ≤ g1) (u6 : 2 * pb - (th - ep - h - 1) = 0) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 - H ≤ chg) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g + zd) (u20 : x = e2 + wp) (u21 : zz = 1) : False := by
  have cg34raw : 37*((-1)*a + (-1)*g1 + (-1)*P + (-1)*wp + (-2)*m + (1)*zz + (2)*th + (-1)*k + (1)*kr + (2)*loss + (-1)*R + (2)*fw + (5)*x + (-1)*sc + (-1)*pb) ≤ (179:ℤ) := by linarith only [u3, u13, u6, u8, u12, u14, u17, u15, u9, u19, u18, u11, u7, u20, u5, u21, u16, u1, u4, u10]
  have cg34 : (-1)*a + (-1)*g1 + (-1)*P + (-1)*wp + (-2)*m + (1)*zz + (2)*th + (-1)*k + (1)*kr + (2)*loss + (-1)*R + (2)*fw + (5)*x + (-1)*sc + (-1)*pb ≤ (4:ℤ) := by
    clear * - cg34raw
    omega
  have cg37raw : 3*((-1)*a + (-1)*g + (-8)*g1 + (-1)*P + (-1)*m + (7)*zz + (-1)*e2 + (2)*th + (3)*loss + (6)*R + (1)*fw + (20)*x + (-1)*ep + (-1)*pb) ≤ (-11:ℤ) := by linarith only [u9, u5, u11, u20, u15, u16, u17, u10, u12, u2, u18, u7, u3, cg34, u0]
  have cg37 : (-1)*a + (-1)*g + (-8)*g1 + (-1)*P + (-1)*m + (7)*zz + (-1)*e2 + (2)*th + (3)*loss + (6)*R + (1)*fw + (20)*x + (-1)*ep + (-1)*pb ≤ (-4:ℤ) := by
    clear * - cg37raw
    omega
  have cg38raw : 3*((-1)*a + (1)*o + (-2)*g + (-6)*g1 + (-1)*zd + (-1)*P + (-2)*m + (5)*zz + (-2)*e2 + (3)*th + (1)*k + (-1)*kr + (4)*loss + (4)*R + (3)*fw + (15)*x + (-1)*sc + (-2)*ep + (-1)*pb) ≤ (2:ℤ) := by linarith only [u9, u21, u12, cg37, u4, u13, u18, u19, u15, u14, cg34, u2, u16]
  have cg38 : (-1)*a + (1)*o + (-2)*g + (-6)*g1 + (-1)*zd + (-1)*P + (-2)*m + (5)*zz + (-2)*e2 + (3)*th + (1)*k + (-1)*kr + (4)*loss + (4)*R + (3)*fw + (15)*x + (-1)*sc + (-2)*ep + (-1)*pb ≤ (0:ℤ) := by
    clear * - cg38raw
    omega
  linarith only [cg38, u0, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u2, u20, u21, u3, u4, u5, u6, u7, u8, u9]

private theorem transportLeaf160 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ th - ep - h - 1) (u3 : 0 ≤ zd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 1) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 - H ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  omega

private theorem transportLeaf161 {a h o g1 wp yy zz e2 k loss R fw x sc chg H : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ a) (u3 : 0 ≤ wp) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g1 - H ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : x = e2 + wp) (u15 : yy ≤ 1) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf162 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u8 : a + h = 2 * o + yy) (u9 : ep - 1 ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf163 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf164 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : 2 * pb - (th - ep - h - 1) = 0) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - 1 - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf165 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : 2 * pb - (th - ep - h - 1) = 1) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - 1 - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf166 {o g g1 zd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ g) (u3 : 0 ≤ m) (u4 : 0 ≤ zd) (u5 : 16 ≤ H) (u6 : 2 * H ≤ g1) (u7 : 2 * ep - 2 ≤ k) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 - H ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2) (u14 : o = 2 * e2 + zz) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf167 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ zd) (u5 : 16 ≤ H) (u6 : 2 * H ≤ g1) (u7 : 2 * ep - 2 ≤ k) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : ep ≤ th - m) (u12 : fw = wp + (R - g1)) (u13 : g + zd ≤ wp) (u14 : g1 - H ≤ chg) (u15 : loss = -(o + 2 * fw)) (u16 : loss ≤ 2 * m - th + 2) (u17 : o = 2 * e2 + zz) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf168 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 16 ≤ H) (u6 : 2 * H ≤ g1) (u7 : 2 * ep - 2 ≤ k) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R)) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf169 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : -1 ≤ h) (u1 : -11 ≤ a + zz + 4 * sc) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ m) (u5 : 0 ≤ zd) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf170 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 2 * ep - 2 ≤ k) (u4 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u5 : ep ≤ th - m) (u6 : fw = wp + (R - g1)) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th + 2) (u9 : m ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : th = o + 2 * g) (u12 : wp = g + zd) (u13 : x = e2 + wp) (u14 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf171 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ chg) (u3 : 0 ≤ wp) (u4 : 0 ≤ zd) (u5 : 2 * ep - 2 ≤ k) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th + 2) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - 1 - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf172 {a h o g1 P wp m yy zz e2 k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ chg) (u5 : 0 ≤ m) (u6 : 2 * ep - 2 ≤ k) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2) (u13 : o = 2 * e2 + zz) (u14 : x = e2 + wp) (u15 : yy ≤ 1) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf173 {a h o g1 P wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ P) (u4 : 0 ≤ chg) (u5 : 2 * ep - 2 ≤ k) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : ep - 1 ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf174 {a h o g g1 P wp m yy zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ chg) (u4 : 0 ≤ g) (u5 : 2 * ep - 2 ≤ k) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : pb = 0) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf175 {a h o g g1 P wp m yy zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ chg) (u4 : 0 ≤ wp) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 0) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf176 {a h o g g1 P wp m yy zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ chg) (u4 : 0 ≤ g) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 1) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf177 {a h o g1 P wp yy zz e2 k loss R fw x sc chg : ℤ} (u0 : -1 ≤ h) (u1 : -11 ≤ a + zz + 4 * sc) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ chg) (u5 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : x = e2 + wp) (u14 : yy ≤ 1) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf178 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 2 * ep - 2 ≤ k) (u4 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u5 : ep ≤ th - m) (u6 : fw = wp + (R - g1)) (u7 : g + zd ≤ wp) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th + 2) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : th = o + 2 * g) (u13 : x = e2 + wp) (u14 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf179 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ zd) (u5 : 2 * ep - 2 ≤ k) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g + zd ≤ wp) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th + 2) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th - m - 1 - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf180 {a h o g1 P wp m yy zz e2 k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ chg) (u5 : 0 ≤ m) (u6 : 2 * ep - 2 ≤ k) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2) (u13 : o = 2 * e2 + zz) (u14 : x = e2 + wp) (u15 : yy ≤ 1) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf181 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ chg) (u4 : 0 ≤ zd) (u5 : 2 * ep - 2 ≤ k) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th + 2) (u12 : o = 2 * e2 + zz) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf182 {a o g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az : ℤ} (u0 : -11 ≤ a + zz + 4 * sc) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ chg) (u4 : 0 ≤ zd) (u5 : 16 * az ≤ 5 * H) (u6 : 16 ≤ H) (u7 : 2 * ep - 2 ≤ k) (u8 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u9 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u10 : Vv = kr - 2 * x) (u11 : fw = wp + (R - g1)) (u12 : g1 = H) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th + 2) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th - m - 1 - a = 2 * R) (u19 : x = e2 + wp) (u20 : zz = 1) : False := by
  have cg33raw : 21*((-2)*a + (-22)*g1 + (1)*wp + (-1)*m + (19)*zz + (1)*e2 + (1)*th + (2)*k + (5)*loss + (21)*R + (46)*x + (-2)*sc + (1)*ep + (1)*chg + (-1)*H) ≤ (-673:ℤ) := by linarith only [u16, u6, u12, u20, u18, u3, u19, u17, u11, u1, u2, u9, u7, u14, u15, u0]
  have cg33 : (-2)*a + (-22)*g1 + (1)*wp + (-1)*m + (19)*zz + (1)*e2 + (1)*th + (2)*k + (5)*loss + (21)*R + (46)*x + (-2)*sc + (1)*ep + (1)*chg + (-1)*H ≤ (-33:ℤ) := by
    clear * - cg33raw
    omega
  have cg34raw : 28*((-1)*a + (-1)*zz + (-1)*e2 + (-1)*kr + (1)*R + (-1)*fw + (1)*x + (1)*Vv + (-4)*sc + (-1)*az) ≤ (347:ℤ) := by linarith only [u3, u8, u5, u10, u17, u19, u7, u20, cg33, u13, u14, u15, u1, u18, u0, u11, u16, u2, u4, u12]
  have cg34 : (-1)*a + (-1)*zz + (-1)*e2 + (-1)*kr + (1)*R + (-1)*fw + (1)*x + (1)*Vv + (-4)*sc + (-1)*az ≤ (12:ℤ) := by
    clear * - cg34raw
    omega
  have cg35raw : 201*((-2)*a + (-15)*g1 + (-1)*zd + (-2)*m + (15)*zz + (1)*e2 + (2)*th + (2)*kr + (5)*loss + (14)*R + (1)*fw + (28)*x + (-3)*Vv + (-1)*sc + (-3)*H + (10)*az) ≤ (-3440:ℤ) := by linarith only [u4, u14, u17, u1, u11, u20, u15, u12, cg33, u16, u19, u10, u8, u13, cg34, u18, u2, u7, u3, u5]
  have cg35 : (-2)*a + (-15)*g1 + (-1)*zd + (-2)*m + (15)*zz + (1)*e2 + (2)*th + (2)*kr + (5)*loss + (14)*R + (1)*fw + (28)*x + (-3)*Vv + (-1)*sc + (-3)*H + (10)*az ≤ (-18:ℤ) := by
    clear * - cg35raw
    omega
  have cg37raw : 5*((-1)*a + (-14)*g1 + (-1)*zd + (1)*wp + (-1)*m + (12)*zz + (1)*e2 + (1)*th + (2)*k + (-1)*kr + (3)*loss + (12)*R + (22)*x + (-3)*Vv + (1)*ep + (-4)*H + (18)*az) ≤ (-73:ℤ) := by linarith only [u11, u20, u13, u7, u9, u12, u19, u17, u8, u18, cg35, u3, u5]
  have cg37 : (-1)*a + (-14)*g1 + (-1)*zd + (1)*wp + (-1)*m + (12)*zz + (1)*e2 + (1)*th + (2)*k + (-1)*kr + (3)*loss + (12)*R + (22)*x + (-3)*Vv + (1)*ep + (-4)*H + (18)*az ≤ (-15:ℤ) := by
    clear * - cg37raw
    omega
  have cg38raw : 11*((-8)*g1 + (-2)*zd + (2)*wp + (6)*zz + (1)*e2 + (1)*kr + (2)*loss + (9)*R + (-1)*fw + (4)*x + (-4)*Vv + (-2)*sc + (1)*ep + (-3)*H + (17)*az) ≤ (31:ℤ) := by linarith only [u2, u19, u15, u8, u13, u10, cg37, u14, u20, u17, u11, u7, u12, u18, u16, u5, u1, u4, cg34]
  have cg38 : (-8)*g1 + (-2)*zd + (2)*wp + (6)*zz + (1)*e2 + (1)*kr + (2)*loss + (9)*R + (-1)*fw + (4)*x + (-4)*Vv + (-2)*sc + (1)*ep + (-3)*H + (17)*az ≤ (2:ℤ) := by
    clear * - cg38raw
    omega
  linarith only [cg38, u1, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u2, u20, u3, u4, u5, u6, u7, u8, u9]

private theorem transportLeaf183 {o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc pb chg H az : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ zd) (u2 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u3 : 6 * H ≤ 16 * az) (u4 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u5 : P = e2 + 2 * wp) (u6 : Vv = kr - 2 * x) (u7 : fw = wp + (R - g1)) (u8 : g - 1 - R - pb ≤ P) (u9 : g1 = H) (u10 : k = 2 * kr) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th + 2) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : pb = 0) (u16 : sc = k + R - g1) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf184 {h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ chg) (u3 : 0 ≤ zd) (u4 : 2 * pb - (th - ep - h - 1) = 0) (u5 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u6 : 6 * H ≤ 16 * az) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : Vv = kr - 2 * x) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = H) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th + 2) (u16 : m ≤ 2 * th) (u17 : o = 2 * e2 + zz) (u18 : sc = k + R - g1) (u19 : th = o + 2 * g) (u20 : wp = g + zd) (u21 : x = e2 + wp) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf185 {h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ chg) (u3 : 0 ≤ zd) (u4 : 2 * pb - (th - ep - h - 1) = 1) (u5 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u6 : 6 * H ≤ 16 * az) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : Vv = kr - 2 * x) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = H) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th + 2) (u16 : m ≤ 2 * th) (u17 : o = 2 * e2 + zz) (u18 : sc = k + R - g1) (u19 : th = o + 2 * g) (u20 : wp = g + zd) (u21 : x = e2 + wp) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf186 {a h o g1 yd wp m yy zz e2 k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ chg) (u4 : 0 ≤ m) (u5 : 0 ≤ yd) (u6 : 16 ≤ H) (u7 : 2 * ep - 2 ≤ k) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2) (u14 : o = 2 * e2 + zz) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf187 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 2 * ep - 2 ≤ k) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u8 : a + h = 2 * o + yy) (u9 : ep - 1 ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf188 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 2 * ep - 2 ≤ k) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf189 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 2 * ep - 2 ≤ k) (u7 : 2 * pb - (th - ep - h - 1) = 0) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - 1 - R - pb ≤ P) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf190 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 2 * ep - 2 ≤ k) (u7 : 2 * pb - (th - ep - h - 1) = 1) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - 1 - R - pb ≤ P) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf191 {o g1 P wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ chg) (u4 : 0 ≤ m) (u5 : 2 * ep - 2 ≤ k) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2) (u11 : o = 2 * e2 + zz) (u12 : x = e2 + wp) (u13 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf192 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ chg) (u4 : 0 ≤ zd) (u5 : 2 * ep - 2 ≤ k) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th + 2) (u13 : o = 2 * e2 + zz) (u14 : th = o + 2 * g) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf193 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 0 ≤ zd) (u6 : 16 ≤ H) (u7 : 2 * ep - 2 ≤ k) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf194 {a h o g g1 zd wp m yy zz e2 k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ g) (u4 : 0 ≤ m) (u5 : 0 ≤ zd) (u6 : 16 ≤ H) (u7 : 2 * H ≤ g1) (u8 : 2 * ep - 2 ≤ k) (u9 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2) (u15 : o = 2 * e2 + zz) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf195 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ g) (u3 : 0 ≤ zd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep - 2 ≤ k) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : ep - 1 ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th + 2) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf196 {o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 2 * H ≤ g1) (u3 : 2 * ep - 2 ≤ k) (u4 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u5 : P = e2 + 2 * wp) (u6 : fw = wp + (R - g1)) (u7 : g - 1 - R - pb ≤ P) (u8 : g1 - H ≤ chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th + 2) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : pb = 0) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf197 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ zd) (u3 : 2 * H ≤ g1) (u4 : 2 * ep - 2 ≤ k) (u5 : 2 * pb - (th - ep - h - 1) = 0) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - 1 - R - pb ≤ P) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th + 2) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf198 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ zd) (u3 : 2 * H ≤ g1) (u4 : 2 * ep - 2 ≤ k) (u5 : 2 * pb - (th - ep - h - 1) = 1) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - 1 - R - pb ≤ P) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th + 2) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf199 {o g1 yd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ m) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u8 : fw = wp + (R - g1)) (u9 : g1 - H ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2) (u12 : o = 2 * e2 + zz) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf200 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u8 : a + h = 2 * o + yy) (u9 : ep - 1 ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf201 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf202 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : 2 * pb - (th - ep - h - 1) = 0) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - 1 - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf203 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : 2 * pb - (th - ep - h - 1) = 1) (u8 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - 1 - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf204 {a h o g1 P wp yy zz e2 k loss R fw x sc chg H : ℤ} (u0 : -1 ≤ h) (u1 : -11 ≤ a + zz + 4 * sc) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf205 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ g) (u3 : 0 ≤ zd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 - H ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf206 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : -11 ≤ a + zz + 4 * sc) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 16 ≤ H) (u6 : 2 * H ≤ g1) (u7 : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R)) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem lossIX06416_exterior_int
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
    (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 0 ∧ zz = 1) ∨ (g1 = H ∧ zd = 0 ∧ zz = 0) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 0)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    24 * (g1 - R) ≤ 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) := by
  by_contra! bad
  have badI : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩ | ⟨hg1c3x0,hg1c3x1,hg1c3x2⟩
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf0 hep0 hchg hg hm ho hzd hdl badI hpeq hloss hsc0x1 hsf hcr0x0 hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf1 hep0 hchg hg hh ho hzd hdl badI hff hpe0x1 hpe0x0 hpeq hg1c0x0 hloss hsc1x1 hsf hcr0x0 hDeq hyy1 hg1c0x1
        · exact transportLeaf2 hep0 hchg hh hwp hzd hdl badI hff hpeq hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf3 hep0 hchg hm ho hwp hdl badI hpeq hloss hsc0x1 hsf hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf4 hep0 hchg hh ho hwp hdl badI hff hpe0x1 hpe0x0 hpeq hg1c0x0 hloss hsc1x1 hsf hDeq hyy1 hg1c0x1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf5 hep0 ha hchg hdl badI hcf hpeq hmp hg1c0x0 hloss hsc1x1 hmcap hsf hpb0x1 hpe1x0 hwr hDeq hg1c0x1
          · exact transportLeaf6 hep0 hchg hh ho hpb1x0 hwp hdl hpb1x1 badI hcf hpeq hmp hg1c0x0 hloss hsc1x1 hsf hwr hDeq hg1c0x1
          · exact transportLeaf7 hep0 hchg hg hh ho hyd hdl hpb2x1 badI hcf hpeq hmp hg1c0x0 hloss hsc1x1 hsf hwr hcr1x0 hDeq hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf8 hep0 hP hchg hm ho hdl badI hcf hpeq hloss hsc0x1 hsf hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf9 hep0 hP hchg hh ho hdl badI hcf hff hpe0x1 hpe0x0 hpeq hg1c0x0 hloss hsc1x1 hsf hDeq hyy1 hg1c0x1
        · exact transportLeaf10 hep0 hchg hg hh hzd hdl badI hff hpeq hcr2x1 hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf11 hep0 hP hchg hm ho hdl badI hcf hpeq hloss hsc0x1 hsf hDeq hg1c1x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf12 hep0 hP hchg hh ho hdl badI hcf hff hpe0x1 hpe0x0 hpeq hg1c1x0 hloss hsc1x1 hsf hDeq hyy1 hg1c1x1
        · exact transportLeaf13 hep0 hP hchg hg hh hzd hdl hratio badI hcf hVeq hff hpeq hg1c1x0 hdeq hloss hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c1x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf11 hep0 hP hchg hm ho hdl badI hcf hpeq hloss hsc0x1 hsf hDeq hg1c1x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf12 hep0 hP hchg hh ho hdl badI hcf hff hpe0x1 hpe0x0 hpeq hg1c1x0 hloss hsc1x1 hsf hDeq hyy1 hg1c1x1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf14 hP ha hchg hg ho hdl badI hcf hff hpeq hmp hg1c1x0 hloss hsf hpb0x1 hpb0x0 hwr hDeq hyy1 hg1c1x1
          · exact transportLeaf15 hep0 hP hchg hh ho hdl hpb1x1 badI hcf hpeq hmp hg1c1x0 hloss hsc1x1 hmcap hsf hwr hDeq hg1c1x1
          · exact transportLeaf16 hep0 hP hchg hg hh ho hdl hpb2x1 badI hcf hpeq hmp hg1c1x0 hloss hsc1x1 hsf hwr hDeq hg1c1x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf11 hep0 hP hchg hm ho hdl badI hcf hpeq hloss hsc0x1 hsf hDeq hg1c1x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf12 hep0 hP hchg hh ho hdl badI hcf hff hpe0x1 hpe0x0 hpeq hg1c1x0 hloss hsc1x1 hsf hDeq hyy1 hg1c1x1
        · exact transportLeaf17 hep0 hchg hg hh ho hzd hdl hratio badI hVeq hff hpeq hcr2x1 hg1c1x0 hdeq hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c1x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf0 hep0 hchg hg hm ho hzd hdl badI hpeq hloss hsc0x1 hsf hcr0x0 hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf18 hep0 hchg hzd hdl badI hpe0x0 hpeq hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf19 hep0 ha hchg hzd hrg0x0 hH hdl hratio badI hVeq hpeq hg1c2x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
            · exact transportLeaf20 ha hchg hratio hrg1x0 badI hcf hVeq hpeq hmp hg1c2x0 hdeq hloss hsc1x1 hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x1 hg1c2x2
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf19 hep0 ha hchg hzd hrg0x0 hH hdl hratio badI hVeq hpeq hg1c2x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
            · exact transportLeaf21 hep0 hchg hh hzd hpb1x1 hratio hrg1x0 badI hcf hVeq hpeq hmp hg1c2x0 hdeq hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf19 hep0 ha hchg hzd hrg0x0 hH hdl hratio badI hVeq hpeq hg1c2x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
            · exact transportLeaf22 hep0 hchg hh hpb2x0 hzd hpb2x1 hratio hrg1x0 badI hcf hVeq hpeq hmp hg1c2x0 hdeq hloss hsc1x1 hsf hSeq hwr hcr0x0 hDeq
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf23 hep0 hchg hm ho hyd hH hdl badI hpeq hg1c2x0 hloss hsc0x1 hsf hcr1x0 hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf24 hep0 hchg hh ho hyd hH hdl badI hff hpe0x1 hpe0x0 hpeq hg1c2x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf25 hep0 hchg hh ho hyd hH hdl badI hcf hff hpeq hmp hg1c2x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf26 hep0 hchg hh ho hyd hH hdl hpb1x1 badI hcf hff hpeq hmp hg1c2x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf27 hep0 hchg hh ho hyd hH hdl hpb2x1 badI hcf hff hpeq hmp hg1c2x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf8 hep0 hP hchg hm ho hdl badI hcf hpeq hloss hsc0x1 hsf hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf28 hep0 hchg hg ho hzd hdl badI hpe0x0 hpeq hcr2x1 hloss hsc1x1 hsf hwr hDeq hg1c2x2
        · exact transportLeaf29 hep0 hchg hh ho hyd hzd hH hdl badI hff hpeq hcr2x0 hcr2x1 hg1c2x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c2x2
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf30 hep0 hg hm ho hzd hH hg1c3x0 hdl badI hpeq hchgLo hloss hsc0x1 hsf hcr0x0 hDeq hg1c3x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf31 hep0 hzd hH hg1c3x0 hdl badI hpe0x0 hpeq hchgLo hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c3x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf32 hep0 hzd hg1c3x0 hdl badI hcf hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hpb0x1 hwr hcr0x0 hDeq hg1c3x2
          · exact transportLeaf33 hep0 hh hzd hg1c3x0 hdl hpb1x1 badI hcf hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c3x2
          · exact transportLeaf34 hep0 hh hzd hg1c3x0 hdl hpb2x1 badI hcf hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c3x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf35 hep0 hm ho hyd hH hg1c3x0 hdl badI hpeq hchgLo hloss hsc0x1 hsf hcr1x0 hDeq hg1c3x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf36 hep0 hh ho hyd hH hg1c3x0 hdl badI hff hpe0x1 hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c3x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf37 hep0 hh ho hyd hH hg1c3x0 hdl badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c3x2
          · exact transportLeaf38 hep0 hh ho hyd hH hg1c3x0 hdl hpb1x1 badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c3x2
          · exact transportLeaf39 hep0 hh ho hyd hH hg1c3x0 hdl hpb2x1 badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c3x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf40 hep0 hP hm ho hH hg1c3x0 hdl badI hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c3x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf41 hep0 hg ho hzd hH hg1c3x0 hdl badI hpe0x0 hpeq hcr2x1 hchgLo hloss hsc1x1 hsf hwr hDeq hg1c3x2
        · exact transportLeaf42 hep0 hh ho hyd hzd hH hg1c3x0 hdl badI hff hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c3x2

private theorem lossIX06416_high_int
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
    (hres : 0 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    24 * (g1 - R) ≤ 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) := by
  by_contra! bad
  have badI : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf0 hep0 hchg hg hm ho hzd hdl badI hpeq hloss hsc0x1 hsf hcr0x0 hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf1 hep0 hchg hg hh ho hzd hdl badI hff hpe0x1 hpe0x0 hpeq hg1c0x0 hloss hsc1x1 hsf hcr0x0 hDeq hyy1 hg1c0x1
        · exact transportLeaf43 hep0 hchg hzd hdl badI ha hpeq hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf3 hep0 hchg hm ho hwp hdl badI hpeq hloss hsc0x1 hsf hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf4 hep0 hchg hh ho hwp hdl badI hff hpe0x1 hpe0x0 hpeq hg1c0x0 hloss hsc1x1 hsf hDeq hyy1 hg1c0x1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf44 hep0 hchg ho hwp hdl badI hcf ha hpeq hmp hg1c0x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hDeq hg1c0x1
          · exact transportLeaf45 hep0 hchg hh ho hwp hdl hpb1x1 badI hcf ha hpeq hmp hg1c0x0 hloss hmcap hsf hpe1x0 hwr hDeq hg1c0x1
          · exact transportLeaf46 hep0 hchg hh ho hwp hdl hpb2x1 badI hcf ha hpeq hmp hg1c0x0 hloss hmcap hsf hpe1x0 hwr hDeq hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf8 hep0 hP hchg hm ho hdl badI hcf hpeq hloss hsc0x1 hsf hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf9 hep0 hP hchg hh ho hdl badI hcf hff hpe0x1 hpe0x0 hpeq hg1c0x0 hloss hsc1x1 hsf hDeq hyy1 hg1c0x1
        · exact transportLeaf47 hep0 hchg hzd hdl badI ha hpeq hcr2x1 hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf11 hep0 hP hchg hm ho hdl badI hcf hpeq hloss hsc0x1 hsf hDeq hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf48 hep0 hP hchg ho hzd hdl badI hcf hpe0x0 hpeq hloss hsc1x1 hsf hwr hcr0x0 hDeq hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf49 hep0 hchg hzd hrg0x0 hH hdl hratio badI hVeq ha hpeq hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
            · exact transportLeaf50 hchg hratio hrg1x0 badI hcf hVeq ha hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x1 hg1c1x2
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf49 hep0 hchg hzd hrg0x0 hH hdl hratio badI hVeq ha hpeq hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
            · exact transportLeaf51 hep0 hh hpb1x1 hratio hrg1x0 badI hcf hVeq ha hpeq hmp hchgLo hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x1 hg1c1x2
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf52 hep0 hchg ho hpb2x0 hyy0 hzd hrg0x0 hdl hratio badI hVeq hff ha hpeq hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hDeq hg1c1x2
            · exact transportLeaf53 hep0 hchg hh hpb2x0 hzd hratio hrg1x0 badI hVeq ha hpeq hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf54 hep0 hP hm ho hdl badI hcf hpeq hchgLo hg1c1x0 hloss hsc0x1 hsf hDeq hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf55 hep0 ho hyd hH hdl badI ha hpe0x1 hpe0x0 hpeq hchgLo hg1c1x0 hloss hsc1x1 hsf hcr1x0 hDeq hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf56 hep0 hh ho hyd hH hdl badI hcf hff hpeq hmp hchgLo hg1c1x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf57 hep0 hh ho hyd hH hdl hpb1x1 badI hcf hff hpeq hmp hchgLo hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf58 hep0 hh ho hyd hH hdl hpb2x1 badI hcf hff hpeq hmp hchgLo hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf54 hep0 hP hm ho hdl badI hcf hpeq hchgLo hg1c1x0 hloss hsc0x1 hsf hDeq hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf59 hep0 ho hyd hzd hH hdl badI hpe0x0 hpeq hcr2x0 hcr2x1 hchgLo hg1c1x0 hloss hsc1x1 hsf hwr hDeq hg1c1x2
        · exact transportLeaf60 hep0 ho hyd hzd hH hdl badI ha hpeq hcr2x0 hcr2x1 hchgLo hg1c1x0 hloss hmcap hsf hpe1x0 hwr hDeq hg1c1x2
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf61 hep0 hP hm ho hH hg1c2x0 hdl badI hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf62 hep0 hP ho hzd hH hg1c2x0 hdl badI hcf hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hwr hcr0x0 hDeq hg1c2x2
        · exact transportLeaf63 hep0 hzd hg1c2x0 hdl badI ha hpeq hchgLo hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf61 hep0 hP hm ho hH hg1c2x0 hdl badI hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf64 hep0 hh ho hyd hH hg1c2x0 hdl badI hff hpe0x1 hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf65 hep0 hg hm ho hyd hg1c2x0 hdl badI hcf hpeq hmp hchgLo hloss hsf hpb0x1 hcr1x0 hDeq hg1c2x2
          · exact transportLeaf66 hep0 hh ho hyd hH hg1c2x0 hdl hpb1x1 badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf67 hep0 hh ho hyd hH hg1c2x0 hdl hpb2x1 badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf61 hep0 hP hm ho hH hg1c2x0 hdl badI hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf68 hep0 hP hh ho hg1c2x0 hdl badI hcf hff hpe0x1 hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hDeq hyy1 hg1c2x2
        · exact transportLeaf69 hep0 ho hyd hzd hH hg1c2x0 hdl badI ha hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hpe1x0 hwr hDeq hg1c2x2

private theorem lossIX06416_exception_int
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
    (hres : 0 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    24 * (g1 - R) ≤ 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) := by
  by_contra! bad
  have badI : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf0 hep0 hchg hg hm ho hzd hdl badI hpeq hloss hsc0x1 hsf hcr0x0 hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf1 hep0 hchg hg hh ho hzd hdl badI hff hpe0x1 hpe0x0 hpeq hg1c0x0 hloss hsc1x1 hsf hcr0x0 hDeq hyy1 hg1c0x1
        · exact transportLeaf70 hep0 hchg hg hh hzd hdl badI hff hpeq hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf3 hep0 hchg hm ho hwp hdl badI hpeq hloss hsc0x1 hsf hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf4 hep0 hchg hh ho hwp hdl badI hff hpe0x1 hpe0x0 hpeq hg1c0x0 hloss hsc1x1 hsf hDeq hyy1 hg1c0x1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf71 hep0 hchg ha hdl badI hcf hpeq hmp hg1c0x0 hloss hsc1x1 hmcap hsf hpb0x1 hpe1x0 hwr hDeq hg1c0x1
          · exact transportLeaf72 hep0 hchg hh ha hdl hpb1x1 badI hcf hpeq hmp hg1c0x0 hloss hsc1x1 hsf hpe1x0 hwr hDeq hg1c0x1
          · exact transportLeaf73 hep0 hchg hh ha hdl hpb2x1 badI hcf hpeq hmp hg1c0x0 hloss hsc1x1 hsf hpe1x0 hwr hDeq hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf8 hep0 hP hchg hm ho hdl badI hcf hpeq hloss hsc0x1 hsf hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf74 hep0 hchg hzd hdl badI hpe0x0 hpeq hcr2x1 hloss hsc1x1 hmcap hsf hwr hDeq hg1c0x1
        · exact transportLeaf75 hep0 hchg hh hwp hzd hdl badI hff hpeq hcr2x1 hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf11 hep0 hP hchg hm ho hdl badI hcf hpeq hloss hsc0x1 hsf hDeq hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf48 hep0 hP hchg ho hzd hdl badI hcf hpe0x0 hpeq hloss hsc1x1 hsf hwr hcr0x0 hDeq hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf76 hep0 hchg hzd ha hrg0x0 hdl hratio badI hcf hVeq hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
            · exact transportLeaf77 hchg ha hratio hrg1x0 badI hcf hVeq hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x1 hg1c1x2
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf78 hep0 hchg hh hzd ha hrg0x0 hdl hpb1x1 hratio badI hcf hVeq hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
            · exact transportLeaf79 hep0 hchg hh ha hpb1x1 hratio hrg1x0 badI hcf hVeq hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x1 hg1c1x2
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf80 hep0 hchg hzd ha hrg0x0 hH hdl hratio badI hVeq hpeq hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
            · exact transportLeaf81 hep0 hchg hh ha hpb2x1 hratio hrg1x0 badI hcf hVeq hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x1 hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf82 hep0 hchg hh hm hyd ha hH hdl badI hff hpeq hg1c1x0 hloss hsc0x1 hsf hcr1x0 hDeq hyy1 hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf83 hep0 hchg hh ho hyd hH hdl badI hff hpe0x1 hpe0x0 hpeq hg1c1x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf84 hep0 hchg hh ho hyd hH hdl badI hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf85 hep0 hchg hh ho hyd hH hdl hpb1x1 badI hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf86 hep0 hchg hh ho hyd hH hdl hpb2x1 badI hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf11 hep0 hP hchg hm ho hdl badI hcf hpeq hloss hsc0x1 hsf hDeq hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf87 hep0 hP hchg ho hzd hdl badI hcf hpe0x0 hpeq hcr2x1 hloss hsc1x1 hsf hwr hDeq hg1c1x2
        · exact transportLeaf88 hep0 hchg hh ho hyd hzd hH hdl badI hff hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c1x2
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf11 hep0 hP hchg hm ho hdl badI hcf hpeq hloss hsc0x1 hsf hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf48 hep0 hP hchg ho hzd hdl badI hcf hpe0x0 hpeq hloss hsc1x1 hsf hwr hcr0x0 hDeq hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf89 hep0 ha hg1c2x0 hdl badI hcf hpeq hmp hchgLo hloss hsc1x1 hsf hpb0x1 hpe1x0 hwr hcr0x0 hDeq hg1c2x1 hg1c2x2
          · exact transportLeaf90 hep0 hh ha hg1c2x0 hdl hpb1x1 badI hcf hpeq hmp hchgLo hloss hsc1x1 hsf hpe1x0 hwr hDeq hg1c2x2
          · exact transportLeaf91 hep0 hh ha hg1c2x0 hdl hpb2x1 badI hcf hpeq hmp hchgLo hloss hsc1x1 hsf hpe1x0 hwr hDeq hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf11 hep0 hP hchg hm ho hdl badI hcf hpeq hloss hsc0x1 hsf hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf64 hep0 hh ho hyd hH hg1c2x0 hdl badI hff hpe0x1 hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf92 hep0 hh ho hyd hH hg1c2x0 hdl badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf66 hep0 hh ho hyd hH hg1c2x0 hdl hpb1x1 badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf67 hep0 hh ho hyd hH hg1c2x0 hdl hpb2x1 badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf61 hep0 hP hm ho hH hg1c2x0 hdl badI hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf93 hep0 hg ho hzd hH hg1c2x0 hdl badI hpe0x0 hpeq hcr2x1 hchgLo hloss hsc1x1 hsf hwr hDeq hg1c2x2
        · exact transportLeaf94 hep0 hh ho hyd hzd hH hg1c2x0 hdl badI hff hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c2x2

private theorem lossIX06416_three_int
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
    (hres : 18 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    24 * (g1 - R) ≤ 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) := by
  by_contra! bad
  have badI : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (-43) + 1 ≤ 24 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf95 hchg hm hzd hres badI ha hpeq hloss hsc0x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf96 hep0 hchg hg hzd hres hh badI hff hpe0x0 hpeq hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c0x1
        · exact transportLeaf97 hchg hwp hzd hres hh badI hff hpeq hg1c0x0 hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf98 hchg hwp hres hh badI hff ha hpeq hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf99 hep0 hchg hwp hres hh badI hff ha hpe0x1 hpeq hg1c0x0 hloss hmcap hsf hSeq hsc1x0 hDeq hyy1 hg1c0x1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf100 hchg hres badI hcf ha hpeq hmp hg1c0x0 hloss hmcap hsf hpb0x1 hSeq hpe1x0 hwr hsc1x0 hDeq hg1c0x1
          · exact transportLeaf101 hep0 hchg hdl hpb1x1 hh badI hcf ha hpeq hmp hg1c0x0 hloss hmcap hsf hpe1x0 hwr hsc1x0 hDeq hg1c0x1
          · exact transportLeaf102 hep0 hchg hwp hres hpb2x1 hh badI hcf hff ha hpeq hmp hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf103 hchg hm hzd hres badI ha hpeq hcr2x1 hloss hsc0x1 hmcap hsf hSeq hwr hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf104 hep0 hchg hg hzd hres hh badI hff hpe0x0 hpeq hcr2x1 hloss hsc1x1 hmcap hsf hSeq hwr hDeq hyy1 hg1c0x1
        · exact transportLeaf105 hchg hwp hzd hres hh badI hff hpeq hcr2x1 hg1c0x0 hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf106 hchg hm hzd hres badI ha hpeq hloss hsc0x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf107 hep0 hchg hg hzd hres hh badI hff hpe0x0 hpeq hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf108 hzd hrg0x0 hH hres hratio badI hVeq ha hpeq hchgLo hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
            · exact transportLeaf109 hchg hzd hratio hrg1x0 badI hVeq ha hpeq hg1c1x0 hdeq hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf108 hzd hrg0x0 hH hres hratio badI hVeq ha hpeq hchgLo hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
            · exact transportLeaf110 hzd hratio hrg1x0 badI hVeq ha hpeq hchgLo hg1c1x0 hdeq hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf108 hzd hrg0x0 hH hres hratio badI hVeq ha hpeq hchgLo hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
            · exact transportLeaf111 hep0 hpb2x0 hzd hh hratio hrg1x0 badI hVeq ha hpeq hchgLo hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf112 ho hyd hH hres hh badI hff hpeq hchgLo hg1c1x0 hloss hsc0x1 hsf hSeq hcr1x0 hDeq hyy1 hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf113 hep0 ho hyd hH hdl hh badI hff hpe0x1 hpe0x0 hpeq hchgLo hg1c1x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf114 hep0 hyd hH hdl hh badI hcf hff ha hpeq hmp hchgLo hg1c1x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf115 hep0 ho hyd hH hdl hpb1x1 hh badI hcf hff hpeq hmp hchgLo hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf116 hep0 ho hyd hH hdl hpb2x1 hh badI hcf hff hpeq hmp hchgLo hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf117 hyd hH hres hh badI hff ha hpeq hcr2x0 hcr2x1 hchgLo hg1c1x0 hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf118 hep0 hchg hg hzd hres hh badI hff hpe0x0 hpeq hcr2x1 hloss hsc1x1 hmcap hsf hSeq hwr hDeq hyy1 hg1c1x2
        · exact transportLeaf119 hchg hyd hzd hH hres hh badI hff ha hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c1x2
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf120 hP ho hH hres hg1c2x0 hh badI hcf hff hpeq hchgLo hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf121 hep0 hg hzd hH hres hg1c2x0 hh badI hff ha hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c2x2
        · exact transportLeaf122 hzd hres hg1c2x0 badI ha hpeq hchgLo hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf123 hep0 hm ho hyd hH hg1c2x0 hdl badI hpeq hchgLo hloss hsc0x1 hsf hcr1x0 hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf124 hep0 hm hyd hH hg1c2x0 hdl hh badI hff ha hpe0x1 hpeq hchgLo hloss hsf hcr1x0 hDeq hyy1 hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf125 hep0 ho hyd hH hg1c2x0 hdl hh badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf126 hep0 ho hyd hH hg1c2x0 hdl hpb1x1 hh badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf127 hep0 ho hyd hH hg1c2x0 hdl hpb2x1 hh badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf120 hP ho hH hres hg1c2x0 hh badI hcf hff hpeq hchgLo hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf128 hep0 hzd hH hg1c2x0 hdl badI hpe0x0 hpeq hcr2x1 hchgLo hloss hsc1x1 hmcap hsf hwr hDeq hg1c2x2
        · exact transportLeaf129 hyd hzd hH hres hg1c2x0 hh badI hff hpeq hcr2x0 hcr2x1 hchgLo hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c2x2

private theorem lossIX06416_one_int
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
    (hres : -10 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    24 * (g1 - R) ≤ 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) := by
  by_contra! bad
  have badI : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (20) + 1 ≤ 24 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf130 hh hres hchg hg hm hzd badI hff hpeq hloss hsc0x1 hmcap hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf131 hh hep0 hchg hwp hzd hdl badI hff hpe0x1 hpeq hg1c0x0 hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hyy1 hg1c0x1
        · exact transportLeaf132 hh hep0 hchg hg hzd hdl badI hff hpeq hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf133 ho hep0 hP hchg hm hdl badI hcf hpeq hloss hsc0x1 hsf hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf134 hh hep0 hP hchg hm hdl badI hcf hff hpe0x1 hpe0x0 hpeq hg1c0x0 hloss hsc1x1 hsf hDeq hyy1 hg1c0x1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf135 ho hep0 hP hchg hm hdl badI hcf hpeq hmp hg1c0x0 hloss hmcap hsf hpb0x1 hwr hDeq hg1c0x1
          · exact transportLeaf136 hh ho hep0 hP hchg hm hdl hpb1x1 badI hcf hpeq hmp hg1c0x0 hloss hsf hwr hDeq hg1c0x1
          · exact transportLeaf137 hh ho hep0 hP hchg hm hdl hpb2x1 badI hcf hpeq hmp hg1c0x0 hloss hsf hwr hDeq hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf138 hep0 hchg hm hzd hdl badI hpeq hcr2x1 hloss hsc0x1 hmcap hsf hwr hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf139 hh hep0 hchg hwp hzd hdl badI hff hpe0x1 hpeq hcr2x1 hg1c0x0 hloss hsc1x1 hmcap hsf hwr hDeq hyy1 hg1c0x1
        · exact transportLeaf140 hh hep0 hchg hg hzd hdl badI hff hpeq hcr2x1 hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf141 hh hres hchg hg hm hzd hsc0x0 badI hff hpeq hloss hsc0x1 hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf142 hep0 hchg hzd hdl badI hpe0x0 hpeq hloss hsc1x1 hsf hwr hsc1x0 hcr0x0 hDeq hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf143 hh hres ha hchg hg hzd hrg0x0 hratio badI hVeq hff hpeq hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c1x2
            · exact transportLeaf144 hchg hzd hratio hrg1x0 badI hcf hVeq hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hmcap hsf hpb0x1 hSeq hwr hcr0x0 hDeq
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf145 hh hres hep0 ha hchg hpb1x0 hzd hrg0x0 hratio badI hVeq hpeq hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
            · exact transportLeaf146 hh hep0 ha hchg hpb1x1 hratio hrg1x0 badI hcf hVeq hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x1 hg1c1x2
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf145 hh hres hep0 ha hchg hpb2x0 hzd hrg0x0 hratio badI hVeq hpeq hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
            · exact transportLeaf147 hh hep0 hchg hpb2x0 hzd hpb2x1 hratio hrg1x0 badI hcf hVeq hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hwr hcr0x0 hDeq
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf148 hh hres ha hchg hyd hH badI hff hpeq hg1c1x0 hloss hsc0x1 hsf hSeq hcr1x0 hDeq hyy1 hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf149 hh ho hep0 hchg hyd hH hdl badI hff hpe0x1 hpe0x0 hpeq hg1c1x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf150 hh ho hep0 hchg hyd hH hdl badI hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf151 hh hres hep0 ha hchg hm hyd hH hpb1x1 badI hcf hff hpeq hmp hg1c1x0 hloss hsf hSeq hwr hcr1x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf152 hh hres hep0 ha hchg hm hyd hH hpb2x1 badI hcf hff hpeq hmp hg1c1x0 hloss hsf hSeq hwr hcr1x0 hDeq hyy1 hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf153 hh hres ha hchg hyd hH badI hff hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf154 hh hres hep0 ha hchg hyd hzd hH badI hff hpe0x0 hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hsc1x1 hsf hSeq hwr hDeq hyy1 hg1c1x2
        · exact transportLeaf155 hh ho hep0 hchg hyd hzd hH hdl badI hff hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c1x2
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf156 ho hep0 hg hm hzd hH hg1c2x0 hdl badI hpeq hchgLo hloss hsc0x1 hsf hcr0x0 hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf157 hh hres hep0 ha hg hzd hH hg1c2x0 badI hff hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf158 hres hzd hg1c2x0 badI hcf hpeq hmp hchgLo hdeq hloss hsc1x1 hmcap hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
          · exact transportLeaf159 hh hres hep0 hpb1x0 hzd hg1c2x0 hpb1x1 badI hcf hpeq hmp hchgLo hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
          · exact transportLeaf160 hh hep0 hpb2x0 hzd hg1c2x0 hdl hpb2x1 badI hcf hpeq hmp hchgLo hloss hsc1x1 hsf hwr hcr0x0 hDeq hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf161 hh hres ha hwp hH hg1c2x0 badI hff hpeq hchgLo hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf162 hh hep0 ha hyd hH hg1c2x0 hdl badI hff hpe0x1 hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf163 hh ho hep0 hyd hH hg1c2x0 hdl badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf164 hh ho hep0 hyd hH hg1c2x0 hdl hpb1x1 badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf165 hh ho hep0 hyd hH hg1c2x0 hdl hpb2x1 badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf166 ho hep0 hg hm hzd hH hg1c2x0 hdl badI hpeq hcr2x1 hchgLo hloss hsc0x1 hsf hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf167 hh hep0 hP ha hzd hH hg1c2x0 hdl badI hcf hff hpe0x0 hpeq hcr2x1 hchgLo hloss hsc1x1 hsf hwr hDeq hyy1 hg1c2x2
        · exact transportLeaf168 hh ho hep0 hyd hzd hH hg1c2x0 hdl badI hff hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c2x2

private theorem lossIX06416_zero_int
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
    (hres : -11 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    24 * (g1 - R) ≤ 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) := by
  by_contra! bad
  have badI : 8 * k + 51 * x + 21 * zz + 2 * chg + 5 * (loss - k) + (30) + 1 ≤ 24 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf169 hh hres hchg hg hm hzd badI hff hpeq hloss hsc0x1 hmcap hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf170 hep0 hchg hzd hdl badI hpe0x0 hpeq hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c0x1
        · exact transportLeaf171 hh hep0 hchg hwp hzd hdl badI hff hpeq hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf172 hh hep0 hP ha hchg hm hdl badI hcf hff hpeq hloss hsc0x1 hsf hDeq hyy1 hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf173 hh ho hep0 hP hchg hdl badI hcf hff hpe0x1 hpeq hg1c0x0 hloss hsc1x1 hmcap hsf hDeq hyy1 hg1c0x1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf174 hh hep0 hP hchg hg hdl badI hcf hff hpeq hmp hg1c0x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hDeq hyy1 hg1c0x1
          · exact transportLeaf175 hh hep0 hP hchg hwp hdl hpb1x1 badI hcf hff hpeq hmp hg1c0x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
          · exact transportLeaf176 hh hep0 hP hchg hg hdl hpb2x1 badI hcf hff hpeq hmp hg1c0x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf177 hh hres hP ha hchg badI hcf hff hpeq hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf178 hep0 hchg hzd hdl badI hpe0x0 hpeq hcr2x1 hloss hsc1x1 hmcap hsf hwr hDeq hg1c0x1
        · exact transportLeaf179 hh hep0 hchg hg hzd hdl badI hff hpeq hcr2x1 hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf180 hh hep0 hP ha hchg hm hdl badI hcf hff hpeq hloss hsc0x1 hsf hDeq hyy1 hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf181 ho hep0 hP hchg hzd hdl badI hcf hpe0x0 hpeq hloss hsc1x1 hsf hwr hcr0x0 hDeq hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf182 hres hep0 ha hchg hzd hrg0x0 hH hdl hratio badI hVeq hpeq hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hDeq hg1c1x2
            · exact transportLeaf183 hchg hzd hratio hrg1x0 badI hcf hVeq hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hmcap hsf hpb0x1 hSeq hwr hcr0x0 hDeq
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf182 hres hep0 ha hchg hzd hrg0x0 hH hdl hratio badI hVeq hpeq hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hDeq hg1c1x2
            · exact transportLeaf184 hh hep0 hchg hzd hpb1x1 hratio hrg1x0 badI hcf hVeq hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf182 hres hep0 ha hchg hzd hrg0x0 hH hdl hratio badI hVeq hpeq hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hDeq hg1c1x2
            · exact transportLeaf185 hh hep0 hchg hzd hpb2x1 hratio hrg1x0 badI hcf hVeq hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf186 hh hep0 ha hchg hm hyd hH hdl badI hff hpeq hg1c1x0 hloss hsc0x1 hsf hcr1x0 hDeq hyy1 hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf187 hh ho hep0 hchg hyd hH hdl badI hff hpe0x1 hpe0x0 hpeq hg1c1x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf188 hh ho hep0 hchg hyd hH hdl badI hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf189 hh ho hep0 hchg hyd hH hdl hpb1x1 badI hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf190 hh ho hep0 hchg hyd hH hdl hpb2x1 badI hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf191 ho hep0 hP hchg hm hdl badI hcf hpeq hloss hsc0x1 hsf hDeq hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf192 ho hep0 hP hchg hzd hdl badI hcf hpe0x0 hpeq hcr2x1 hloss hsc1x1 hsf hwr hDeq hg1c1x2
        · exact transportLeaf193 hh ho hep0 hchg hyd hzd hH hdl badI hff hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c1x2
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf194 hh hep0 ha hg hm hzd hH hg1c2x0 hdl badI hff hpeq hchgLo hloss hsc0x1 hsf hcr0x0 hDeq hyy1 hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf195 hh hep0 hg hzd hg1c2x0 hdl badI hff hpe0x1 hpeq hchgLo hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hyy1 hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf196 hep0 hzd hg1c2x0 hdl badI hcf hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hpb0x1 hwr hcr0x0 hDeq hg1c2x2
          · exact transportLeaf197 hh hep0 hzd hg1c2x0 hdl hpb1x1 badI hcf hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c2x2
          · exact transportLeaf198 hh hep0 hzd hg1c2x0 hdl hpb2x1 badI hcf hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf199 ho hep0 hm hyd hH hg1c2x0 hdl badI hpeq hchgLo hloss hsc0x1 hsf hcr1x0 hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf200 hh ho hep0 hyd hH hg1c2x0 hdl badI hff hpe0x1 hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf201 hh ho hep0 hyd hH hg1c2x0 hdl badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf202 hh ho hep0 hyd hH hg1c2x0 hdl hpb1x1 badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf203 hh ho hep0 hyd hH hg1c2x0 hdl hpb2x1 badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf204 hh hres hP ha hH hg1c2x0 badI hcf hff hpeq hchgLo hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf205 ho hep0 hg hzd hH hg1c2x0 hdl badI hpe0x0 hpeq hcr2x1 hchgLo hloss hsc1x1 hsf hwr hDeq hg1c2x2
        · exact transportLeaf206 hh ho hres hyd hzd hH hg1c2x0 badI hff hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c2x2

theorem TerminalPointRows.loss_I_X06416 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (az orderH charge : ℤ) (hH : 16 ≤ orderH)
    (ratioOrder : 4 * az = n.secondDenominator + 4 * n.terminalDenominator +
      3 * n.terminalVOrder - n.resultantDirection - n.finalSource)
    (chargeNonnegative : 0 ≤ charge) (chargeLower : n.secondNumerator - orderH ≤ charge)
    (g1ZeroOrH : n.secondNumerator ≤ 0 ∨ orderH ≤ n.secondNumerator)
    (g1HOr2H : n.secondNumerator ≤ orderH ∨ 2 * orderH ≤ n.secondNumerator)
    (ratioGap : 16 * az ≤ 5 * orderH ∨ 6 * orderH ≤ 16 * az) :
    24 * (n.secondNumerator - n.firstDirection) ≤ 8 * n.determinant + 51 * n.terminalDenominator + 21 * n.finalSource + 2 * charge + 5 * n.signedCost + k.lossIBonusX06416 := by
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusX06416, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossIX06416_exterior_int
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusX06416, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossIX06416_high_int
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusX06416, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossIX06416_exception_int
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusX06416, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossIX06416_three_int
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusX06416, mul_one] at hsc hpe hpb ⊢
    have hgoal := lossIX06416_one_int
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusX06416, mul_one] at hsc hpe hpb ⊢
    have hgoal := lossIX06416_zero_int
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
