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
def TerminalSiteKind.lossIBonusX16416 : TerminalSiteKind → ℤ
  | .three => -38
  | .one => 25
  | .zero => 35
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

private theorem transportLeaf0 {o g g1 zd wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ zd) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : o = 2 * e2 + zz) (u12 : wp = g + zd) (u13 : x = e2 + wp) (u14 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf1 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 0 ≤ zd) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf2 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ h) (u4 : 0 ≤ zd) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  omega

private theorem transportLeaf3 {o g1 wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ wp) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 0) (u10 : o = 2 * e2 + zz) (u11 : x = e2 + wp) (u12 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12]

private theorem transportLeaf4 {a h o g1 wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ wp) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf5 {o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ o) (u3 : 0 ≤ wp) (u4 : 2 * ep ≤ k) (u5 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : g - R - pb ≤ P) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf6 {a h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 0 ≤ chg) (u3 : 0 ≤ h) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf7 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 0 ≤ yd) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = 0) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 0) : False := by
  have cg34raw : 2*((-1)*a + (-2)*h + (1)*o + (2)*g + (1)*g1 + (-2)*wp + (1)*yy + (1)*e2 + (-1)*R + (-1)*ep + (-2)*pb) ≤ (-1:ℤ) := by linarith only [u16, u7, u2, u17, u18, u0, u21, u10, u13, u15, u20, u9, u3, u5, u12, u4]
  have cg34 : (-1)*a + (-2)*h + (1)*o + (2)*g + (1)*g1 + (-2)*wp + (1)*yy + (1)*e2 + (-1)*R + (-1)*ep + (-2)*pb ≤ (-1:ℤ) := by
    clear * - cg34raw
    omega
  have cg36raw : 2*((-2)*o + (-12)*g1 + (-1)*wp + (8)*zz + (1)*e2 + (1)*k + (2)*loss + (12)*R + (-1)*fw + (26)*x + (1)*ep + (1)*chg) ≤ (-1:ℤ) := by linarith only [u6, u21, u13, u4, u14, u5, u8, u18, u15, u19]
  have cg36 : (-2)*o + (-12)*g1 + (-1)*wp + (8)*zz + (1)*e2 + (1)*k + (2)*loss + (12)*R + (-1)*fw + (26)*x + (1)*ep + (1)*chg ≤ (-1:ℤ) := by
    clear * - cg36raw
    omega
  have cg37raw : 24*((-3)*h + (-1)*o + (-1)*g + (-1)*g1 + (-1)*wp + (1)*m + (1)*yy + (1)*e2 + (1)*th + (2)*R + (-1)*fw + (2)*x + (-2)*ep + (-3)*pb) ≤ (-29:ℤ) := by linarith only [u6, u11, u17, u19, u20, u13, u10, u3, u16, u14, u15, u21, cg36, u1, u0, u2, u7, cg34, u4]
  have cg37 : (-3)*h + (-1)*o + (-1)*g + (-1)*g1 + (-1)*wp + (1)*m + (1)*yy + (1)*e2 + (1)*th + (2)*R + (-1)*fw + (2)*x + (-2)*ep + (-3)*pb ≤ (-2:ℤ) := by
    clear * - cg37raw
    omega
  linarith only [cg36, cg37, u0, u1, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u2, u20, u21, u4, u5, u6, u7, u9]

private theorem transportLeaf8 {o g1 P wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : o = 2 * e2 + zz) (u12 : x = e2 + wp) (u13 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf9 {a h o g1 P wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf10 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ h) (u4 : 0 ≤ zd) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g + zd ≤ wp) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  omega

private theorem transportLeaf11 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ m) (u3 : 0 ≤ zd) (u4 : 2 * ep ≤ k) (u5 : 2 * m ≤ th) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 0) (u10 : o = 2 * e2 + zz) (u11 : th = o + 2 * g) (u12 : wp = g + zd) (u13 : x = e2 + wp) (u14 : zz = 1) : False := by
  omega

private theorem transportLeaf12 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 2 * ep ≤ k) (u4 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : ep ≤ th - m) (u6 : fw = wp + (R - g1)) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th) (u9 : o = 2 * e2 + zz) (u10 : th = o + 2 * g) (u11 : th ≤ 2 * m) (u12 : wp = g + zd) (u13 : x = e2 + wp) (u14 : zz = 1) : False := by
  omega

private theorem transportLeaf13 {a h o g g1 zd wp m yy zz e2 th k kr loss R fw x Vv sc ep chg az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ h) (u4 : 0 ≤ zd) (u5 : 2 * ep ≤ k) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : Vv = kr - 2 * x) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g1 = 0) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th - m - a = 2 * R) (u19 : th = o + 2 * g) (u20 : wp = g + zd) (u21 : x = e2 + wp) (u22 : yy ≤ 1) (u23 : zz = 1) : False := by
  have cg40raw : 2*((1)*zd + (-1)*wp + (-2)*zz + (-2)*e2 + (-1)*th + (-1)*kr + (-1)*fw + (3)*x + (2)*Vv + (-1)*sc + (1)*ep + (-3)*az) ≤ (-1:ℤ) := by linarith only [u20, u6, u21, u10, u17, u14, u8, u12, u13, u15, u23, u5, u19, u16, u0]
  have cg40 : (1)*zd + (-1)*wp + (-2)*zz + (-2)*e2 + (-1)*th + (-1)*kr + (-1)*fw + (3)*x + (2)*Vv + (-1)*sc + (1)*ep + (-3)*az ≤ (-1:ℤ) := by
    clear * - cg40raw
    omega
  have cg199raw : 3*((1)*o + (1)*g + (-8)*g1 + (-1)*m + (5)*zz + (-1)*th + (1)*k + (3)*loss + (8)*R + (1)*fw + (17)*x) ≤ (-2:ℤ) := by linarith only [u7, u14, u15, u19, u13, u1, u23]
  have cg199 : (1)*o + (1)*g + (-8)*g1 + (-1)*m + (5)*zz + (-1)*th + (1)*k + (3)*loss + (8)*R + (1)*fw + (17)*x ≤ (-1:ℤ) := by
    clear * - cg199raw
    omega
  have cg220raw : 2*((-1)*h + (3)*o + (1)*g + (-4)*g1 + (1)*m + (1)*yy + (3)*zz + (-3)*th + (1)*kr + (2)*loss + (5)*R + (2)*fw + (8)*x) ≤ (1:ℤ) := by linarith only [u16, u9, u12, u11, u18, u19, u13, u21, u22, u15, u23, cg199, u10, u3]
  have cg220 : (-1)*h + (3)*o + (1)*g + (-4)*g1 + (1)*m + (1)*yy + (3)*zz + (-3)*th + (1)*kr + (2)*loss + (5)*R + (2)*fw + (8)*x ≤ (0:ℤ) := by
    clear * - cg220raw
    omega
  have cg229raw : 2*((-1)*h + (3)*o + (-2)*g1 + (-1)*zd + (1)*m + (1)*yy + (2)*zz + (-1)*e2 + (-2)*th + (2)*kr + (1)*loss + (4)*R + (1)*fw + (1)*x + (-2)*Vv + (2)*az) ≤ (1:ℤ) := by linarith only [u12, u11, u16, u8, u2, u17, u4, u23, u6, u9, u18, cg220]
  have cg229 : (-1)*h + (3)*o + (-2)*g1 + (-1)*zd + (1)*m + (1)*yy + (2)*zz + (-1)*e2 + (-2)*th + (2)*kr + (1)*loss + (4)*R + (1)*fw + (1)*x + (-2)*Vv + (2)*az ≤ (0:ℤ) := by
    clear * - cg229raw
    omega
  linarith only [cg229, cg40, u0, u10, u12, u13, u14, u16, u17, u18, u19, u20, u21, u23, u4, u6, u8, u9]

private theorem transportLeaf14 {o g1 P wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : o = 2 * e2 + zz) (u12 : x = e2 + wp) (u13 : zz = 1) : False := by
  omega

private theorem transportLeaf15 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  omega

private theorem transportLeaf16 {o g g1 P wp m zz e2 k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ m) (u5 : 0 ≤ o) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf17 {h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ h) (u4 : 0 ≤ m) (u5 : 0 ≤ o) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 0) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf18 {a h o g g1 P wp m yy zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ h) (u4 : 0 ≤ th - ep - h) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : th ≤ 2 * m) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  omega

private theorem transportLeaf19 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ m) (u3 : 0 ≤ zd) (u4 : 2 * ep ≤ k) (u5 : 2 * m ≤ th) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : fw = wp + (R - g1)) (u8 : g + zd ≤ wp) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : o = 2 * e2 + zz) (u12 : th = o + 2 * g) (u13 : x = e2 + wp) (u14 : zz = 1) : False := by
  omega

private theorem transportLeaf20 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 2 * ep ≤ k) (u4 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : ep ≤ th - m) (u6 : fw = wp + (R - g1)) (u7 : g + zd ≤ wp) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th) (u10 : o = 2 * e2 + zz) (u11 : th = o + 2 * g) (u12 : th ≤ 2 * m) (u13 : x = e2 + wp) (u14 : zz = 1) : False := by
  omega

private theorem transportLeaf21 {a h o g g1 zd wp m yy zz e2 th k kr loss R fw x Vv sc ep chg az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ h) (u4 : 0 ≤ zd) (u5 : 2 * ep ≤ k) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : Vv = kr - 2 * x) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd ≤ wp) (u12 : g1 = 0) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : m ≤ 2 * th) (u17 : o = 2 * e2 + zz) (u18 : sc = k + R - g1) (u19 : th - m - a = 2 * R) (u20 : th = o + 2 * g) (u21 : x = e2 + wp) (u22 : yy ≤ 1) (u23 : zz = 1) : False := by
  have cg37raw : 2*((-1)*o + (-1)*g + (1)*g1 + (1)*zd + (1)*m + (-1)*zz + (1)*e2 + (-1)*th + (-1)*k + (-2)*kr + (-1)*R + (4)*x + (3)*Vv + (1)*ep + (-3)*az) ≤ (-1:ℤ) := by linarith only [u10, u20, u8, u14, u23, u6, u17, u15, u21, u16, u5, u11, u18, u0, u13]
  have cg37 : (-1)*o + (-1)*g + (1)*g1 + (1)*zd + (1)*m + (-1)*zz + (1)*e2 + (-1)*th + (-1)*k + (-2)*kr + (-1)*R + (4)*x + (3)*Vv + (1)*ep + (-3)*az ≤ (-1:ℤ) := by
    clear * - cg37raw
    omega
  have cg38raw : 15*((1)*a + (-3)*o + (-1)*g + (-24)*g1 + (1)*zd + (-1)*wp + (1)*m + (16)*zz + (1)*e2 + (-1)*th + (3)*k + (4)*loss + (25)*R + (-2)*fw + (51)*x + (1)*Vv + (-1)*sc + (1)*ep + (1)*chg + (-2)*az) ≤ (-8:ℤ) := by linarith only [u16, u7, u21, u6, u17, u15, u20, u14, u8, u18, u10, u22, u9, u11, u12, u3, u1, u23, u19, u2, u5, cg37]
  have cg38 : (1)*a + (-3)*o + (-1)*g + (-24)*g1 + (1)*zd + (-1)*wp + (1)*m + (16)*zz + (1)*e2 + (-1)*th + (3)*k + (4)*loss + (25)*R + (-2)*fw + (51)*x + (1)*Vv + (-1)*sc + (1)*ep + (1)*chg + (-2)*az ≤ (-1:ℤ) := by
    clear * - cg38raw
    omega
  have cg39raw : 15*((1)*a + (-4)*o + (-2)*g + (-2)*g1 + (2)*zd + (-1)*wp + (1)*e2 + (-3)*kr + (2)*R + (-2)*fw + (9)*x + (4)*Vv + (-1)*sc + (2)*ep + (-5)*az) ≤ (-4:ℤ) := by linarith only [u7, u21, u6, u17, u15, u20, u14, u8, u18, u10, u22, u9, u11, u12, u3, u1, u13, u23, u19, u2, u5, cg37]
  have cg39 : (1)*a + (-4)*o + (-2)*g + (-2)*g1 + (2)*zd + (-1)*wp + (1)*e2 + (-3)*kr + (2)*R + (-2)*fw + (9)*x + (4)*Vv + (-1)*sc + (2)*ep + (-5)*az ≤ (-1:ℤ) := by
    clear * - cg39raw
    omega
  have cg40raw : 64*((1)*a + (-1)*h + (-5)*o + (-4)*g + (-17)*g1 + (2)*zd + (-3)*wp + (2)*m + (1)*yy + (12)*zz + (-1)*th + (1)*k + (-4)*kr + (3)*loss + (17)*R + (-2)*fw + (46)*x + (4)*Vv + (1)*ep + (-5)*az) ≤ (-23:ℤ) := by linarith only [u12, u0, cg38, cg39, u22, u20, u18, u19, u23, cg37, u4, u10, u9, u8, u17, u14, u6, u16, u21, u2, u3, u13, u1]
  have cg40 : (1)*a + (-1)*h + (-5)*o + (-4)*g + (-17)*g1 + (2)*zd + (-3)*wp + (2)*m + (1)*yy + (12)*zz + (-1)*th + (1)*k + (-4)*kr + (3)*loss + (17)*R + (-2)*fw + (46)*x + (4)*Vv + (1)*ep + (-5)*az ≤ (-1:ℤ) := by
    clear * - cg40raw
    omega
  have cg42raw : 2*((-1)*h + (-4)*o + (-4)*g + (-12)*g1 + (1)*zd + (-1)*wp + (1)*m + (1)*yy + (8)*zz + (1)*e2 + (-1)*th + (1)*k + (-3)*kr + (2)*loss + (11)*R + (-2)*fw + (29)*x + (2)*Vv + (2)*ep + (-3)*az) ≤ (-1:ℤ) := by linarith only [cg38, cg39, u22, u20, u18, u19, u23, cg37, u4, u9, u8, u17, u6, u16, u2, u3, u13, u1]
  have cg42 : (-1)*h + (-4)*o + (-4)*g + (-12)*g1 + (1)*zd + (-1)*wp + (1)*m + (1)*yy + (8)*zz + (1)*e2 + (-1)*th + (1)*k + (-3)*kr + (2)*loss + (11)*R + (-2)*fw + (29)*x + (2)*Vv + (2)*ep + (-3)*az ≤ (-1:ℤ) := by
    clear * - cg42raw
    omega
  have cg45raw : 3*((-2)*h + (-3)*o + (-4)*g + (-13)*g1 + (2)*zd + (-3)*wp + (2)*m + (2)*yy + (7)*zz + (-1)*e2 + (-1)*th + (1)*k + (-4)*kr + (2)*loss + (12)*R + (-2)*fw + (33)*x + (3)*Vv + (1)*ep + (-4)*az) ≤ (-4:ℤ) := by linarith only [u14, u2, u13, u8, cg42, u9, u21, u11, u17, u19, u12, cg40, u20, u3, u22, cg37, u23, u0]
  have cg45 : (-2)*h + (-3)*o + (-4)*g + (-13)*g1 + (2)*zd + (-3)*wp + (2)*m + (2)*yy + (7)*zz + (-1)*e2 + (-1)*th + (1)*k + (-4)*kr + (2)*loss + (12)*R + (-2)*fw + (33)*x + (3)*Vv + (1)*ep + (-4)*az ≤ (-2:ℤ) := by
    clear * - cg45raw
    omega
  have cg48raw : 2*((-1)*h + (-2)*o + (-3)*g + (-6)*g1 + (1)*zd + (-1)*wp + (1)*m + (1)*yy + (3)*zz + (-2)*kr + (1)*loss + (6)*R + (-1)*fw + (15)*x + (1)*Vv + (2)*ep + (-2)*az) ≤ (-3:ℤ) := by linarith only [u13, u8, u21, u23, cg45, u20, u12, u5]
  have cg48 : (-1)*h + (-2)*o + (-3)*g + (-6)*g1 + (1)*zd + (-1)*wp + (1)*m + (1)*yy + (3)*zz + (-2)*kr + (1)*loss + (6)*R + (-1)*fw + (15)*x + (1)*Vv + (2)*ep + (-2)*az ≤ (-2:ℤ) := by
    clear * - cg48raw
    omega
  have cg49raw : 2*((1)*a + (-6)*o + (-4)*g + (-6)*g1 + (1)*zd + (-1)*wp + (1)*m + (4)*zz + (2)*e2 + (-1)*th + (-3)*kr + (1)*loss + (6)*R + (-2)*fw + (19)*x + (3)*Vv + (2)*ep + (-4)*az) ≤ (-3:ℤ) := by linarith only [u9, u18, u23, u4, u20, cg42, u12, u17, u16, cg39]
  have cg49 : (1)*a + (-6)*o + (-4)*g + (-6)*g1 + (1)*zd + (-1)*wp + (1)*m + (4)*zz + (2)*e2 + (-1)*th + (-3)*kr + (1)*loss + (6)*R + (-2)*fw + (19)*x + (3)*Vv + (2)*ep + (-4)*az ≤ (-2:ℤ) := by
    clear * - cg49raw
    omega
  have cg50raw : 14*((1)*a + (-5)*o + (-3)*g + (-6)*g1 + (3)*zd + (-2)*wp + (1)*m + (3)*zz + (1)*e2 + (-4)*kr + (1)*loss + (6)*R + (-2)*fw + (18)*x + (4)*Vv + (-1)*sc + (3)*ep + (-6)*az) ≤ (-19:ℤ) := by linarith only [u20, cg39, u6, u18, u21, u13, u14, u23, u9, u11, u0, u17, cg37, u10, u8, cg48, u15, u5, u2]
  have cg50 : (1)*a + (-5)*o + (-3)*g + (-6)*g1 + (3)*zd + (-2)*wp + (1)*m + (3)*zz + (1)*e2 + (-4)*kr + (1)*loss + (6)*R + (-2)*fw + (18)*x + (4)*Vv + (-1)*sc + (3)*ep + (-6)*az ≤ (-2:ℤ) := by
    clear * - cg50raw
    omega
  have cg51raw : 30*((1)*a + (-1)*h + (-6)*o + (-6)*g + (-8)*g1 + (3)*zd + (-1)*wp + (3)*m + (1)*yy + (4)*zz + (3)*e2 + (-1)*th + (-5)*kr + (2)*loss + (9)*R + (-1)*fw + (27)*x + (6)*Vv + (-1)*sc + (2)*ep + (-8)*az) ≤ (-91:ℤ) := by linarith only [u9, u18, u21, u4, u17, cg37, cg50, u14, u12, cg48, u23, u6, u8, u3, u0, u20, u22, u19, u16, u13, cg49]
  have cg51 : (1)*a + (-1)*h + (-6)*o + (-6)*g + (-8)*g1 + (3)*zd + (-1)*wp + (3)*m + (1)*yy + (4)*zz + (3)*e2 + (-1)*th + (-5)*kr + (2)*loss + (9)*R + (-1)*fw + (27)*x + (6)*Vv + (-1)*sc + (2)*ep + (-8)*az ≤ (-4:ℤ) := by
    clear * - cg51raw
    omega
  have cg52raw : 73*((-3)*o + (-4)*g + (-1)*g1 + (1)*zd + (1)*m + (-1)*zz + (-2)*k + (1)*loss + (-1)*R + (9)*x + (4)*Vv + (-1)*ep + (-6)*az) ≤ (-88:ℤ) := by linarith only [u23, cg37, u13, u8, u6, u17, u20, u14, u15, u12, u22, u9, u21, u4, cg51, u10, u18, u19, u0, u3, u2, u16]
  have cg52 : (-3)*o + (-4)*g + (-1)*g1 + (1)*zd + (1)*m + (-1)*zz + (-2)*k + (1)*loss + (-1)*R + (9)*x + (4)*Vv + (-1)*ep + (-6)*az ≤ (-2:ℤ) := by
    clear * - cg52raw
    omega
  have cg53raw : 28*((3)*a + (-1)*h + (-9)*o + (-6)*g + (-9)*g1 + (4)*zd + (-2)*wp + (3)*m + (1)*yy + (3)*zz + (3)*e2 + (-2)*th + (-7)*kr + (2)*loss + (11)*R + (-2)*fw + (33)*x + (8)*Vv + (-1)*sc + (4)*ep + (-12)*az) ≤ (-123:ℤ) := by linarith only [u17, cg49, u6, cg39, u10, u18, u2, u4, cg48, u14, u22, u19, u21, u20, u13, u11, u8, cg51, u3, u9, u23]
  have cg53 : (3)*a + (-1)*h + (-9)*o + (-6)*g + (-9)*g1 + (4)*zd + (-2)*wp + (3)*m + (1)*yy + (3)*zz + (3)*e2 + (-2)*th + (-7)*kr + (2)*loss + (11)*R + (-2)*fw + (33)*x + (8)*Vv + (-1)*sc + (4)*ep + (-12)*az ≤ (-5:ℤ) := by
    clear * - cg53raw
    omega
  have cg56raw : 3*((3)*a + (-1)*h + (-10)*o + (-7)*g + (-11)*g1 + (3)*zd + (-4)*wp + (3)*m + (1)*yy + (6)*zz + (2)*e2 + (-2)*th + (1)*k + (-6)*kr + (2)*loss + (13)*R + (-2)*fw + (36)*x + (6)*Vv + (-1)*sc + (3)*ep + (-8)*az) ≤ (-10:ℤ) := by linarith only [cg45, u2, u17, u23, u12, u20, u10, u11, u19, u8, u21, u9, u22, u18, u3, cg49, cg53]
  have cg56 : (3)*a + (-1)*h + (-10)*o + (-7)*g + (-11)*g1 + (3)*zd + (-4)*wp + (3)*m + (1)*yy + (6)*zz + (2)*e2 + (-2)*th + (1)*k + (-6)*kr + (2)*loss + (13)*R + (-2)*fw + (36)*x + (6)*Vv + (-1)*sc + (3)*ep + (-8)*az ≤ (-4:ℤ) := by
    clear * - cg56raw
    omega
  have cg58raw : 2*((-1)*a + (-1)*h + (-1)*o + (-4)*g + (-3)*g1 + (1)*zd + (-1)*wp + (1)*m + (1)*yy + (-1)*zz + (-1)*e2 + (-1)*k + (-1)*kr + (1)*loss + (1)*R + (14)*x + (5)*Vv + (-1)*sc + (-6)*az) ≤ (-5:ℤ) := by linarith only [cg52, u9, u17, u18, u16, u20, u12, u23, u4, u19, u21, u10, u6, u11, u13, cg51, u8, u2]
  have cg58 : (-1)*a + (-1)*h + (-1)*o + (-4)*g + (-3)*g1 + (1)*zd + (-1)*wp + (1)*m + (1)*yy + (-1)*zz + (-1)*e2 + (-1)*k + (-1)*kr + (1)*loss + (1)*R + (14)*x + (5)*Vv + (-1)*sc + (-6)*az ≤ (-3:ℤ) := by
    clear * - cg58raw
    omega
  have cg59raw : 10*((2)*a + (-2)*h + (-10)*o + (-10)*g + (-11)*g1 + (6)*zd + (-3)*wp + (3)*m + (2)*yy + (2)*zz + (1)*e2 + (-1)*th + (-1)*k + (-9)*kr + (4)*loss + (11)*R + (-1)*fw + (50)*x + (15)*Vv + (-2)*sc + (4)*ep + (-21)*az) ≤ (-63:ℤ) := by linarith only [u21, cg53, cg56, u3, u14, u12, u18, u23, u10, u13, cg58, u17, u6, u8, u15, u9, u22, u20, u2, u11, u19, u4]
  have cg59 : (2)*a + (-2)*h + (-10)*o + (-10)*g + (-11)*g1 + (6)*zd + (-3)*wp + (3)*m + (2)*yy + (2)*zz + (1)*e2 + (-1)*th + (-1)*k + (-9)*kr + (4)*loss + (11)*R + (-1)*fw + (50)*x + (15)*Vv + (-2)*sc + (4)*ep + (-21)*az ≤ (-7:ℤ) := by
    clear * - cg59raw
    omega
  have cg60raw : 5*((1)*a + (-1)*h + (-6)*o + (-7)*g + (-7)*g1 + (3)*zd + (-3)*wp + (1)*m + (1)*yy + (2)*zz + (-5)*kr + (3)*loss + (7)*R + (29)*x + (7)*Vv + (-1)*sc + (2)*ep + (-10)*az) ≤ (-21:ℤ) := by linarith only [cg53, cg56, u14, u12, u18, u23, u10, u13, cg58, u17, u6, u8, u15, u9, u20, u2, u11, u19, u4]
  have cg60 : (1)*a + (-1)*h + (-6)*o + (-7)*g + (-7)*g1 + (3)*zd + (-3)*wp + (1)*m + (1)*yy + (2)*zz + (-5)*kr + (3)*loss + (7)*R + (29)*x + (7)*Vv + (-1)*sc + (2)*ep + (-10)*az ≤ (-5:ℤ) := by
    clear * - cg60raw
    omega
  have cg61raw : 2*((1)*a + (-1)*h + (-7)*o + (-8)*g + (-20)*g1 + (4)*zd + (-3)*wp + (2)*m + (1)*yy + (10)*zz + (1)*e2 + (-5)*kr + (5)*loss + (20)*R + (-1)*fw + (59)*x + (10)*Vv + (-2)*sc + (4)*ep + (1)*chg + (-13)*az) ≤ (-11:ℤ) := by linarith only [u13, u6, u7, u19, u5, cg58, u8, u17, u20, cg50, cg60]
  have cg61 : (1)*a + (-1)*h + (-7)*o + (-8)*g + (-20)*g1 + (4)*zd + (-3)*wp + (2)*m + (1)*yy + (10)*zz + (1)*e2 + (-5)*kr + (5)*loss + (20)*R + (-1)*fw + (59)*x + (10)*Vv + (-2)*sc + (4)*ep + (1)*chg + (-13)*az ≤ (-6:ℤ) := by
    clear * - cg61raw
    omega
  have cg63raw : 72*((-3)*h + (-6)*o + (-9)*g + (-21)*g1 + (5)*zd + (-4)*wp + (2)*m + (3)*yy + (8)*zz + (-2)*e2 + (-1)*th + (-10)*kr + (6)*loss + (19)*R + (-2)*fw + (70)*x + (14)*Vv + (-1)*sc + (3)*ep + (-18)*az) ≤ (-565:ℤ) := by linarith only [u19, u18, u14, u20, u6, u13, u15, u4, u9, u21, cg60, u17, u11, u12, u23, u3, u22, u10, u1, u8, cg58, u7, cg59]
  have cg63 : (-3)*h + (-6)*o + (-9)*g + (-21)*g1 + (5)*zd + (-4)*wp + (2)*m + (3)*yy + (8)*zz + (-2)*e2 + (-1)*th + (-10)*kr + (6)*loss + (19)*R + (-2)*fw + (70)*x + (14)*Vv + (-1)*sc + (3)*ep + (-18)*az ≤ (-8:ℤ) := by
    clear * - cg63raw
    omega
  have cg64raw : 195*((1)*a + (-7)*o + (-6)*g + (-12)*g1 + (5)*zd + (-5)*wp + (1)*m + (4)*zz + (-1)*th + (1)*k + (-7)*kr + (5)*loss + (11)*R + (2)*fw + (47)*x + (11)*Vv + (-3)*sc + (4)*ep + (-15)*az) ≤ (-1279:ℤ) := by linarith only [u17, u18, u9, u8, u13, u6, u16, cg60, u12, cg37, u10, u14, u1, u23, u2, u21, u19, u20, u5, u11, cg61, u15]
  have cg64 : (1)*a + (-7)*o + (-6)*g + (-12)*g1 + (5)*zd + (-5)*wp + (1)*m + (4)*zz + (-1)*th + (1)*k + (-7)*kr + (5)*loss + (11)*R + (2)*fw + (47)*x + (11)*Vv + (-3)*sc + (4)*ep + (-15)*az ≤ (-7:ℤ) := by
    clear * - cg64raw
    omega
  have cg65raw : 5*((1)*a + (-6)*o + (-6)*g + (-7)*g1 + (4)*zd + (-4)*wp + (2)*zz + (-1)*k + (-4)*kr + (4)*loss + (6)*R + (2)*fw + (33)*x + (9)*Vv + (-2)*sc + (4)*ep + (-13)*az) ≤ (-23:ℤ) := by linarith only [u18, u9, u8, u6, u16, cg60, u12, cg37, u10, u14, u1, u2, u21, u19, u20, u5, u11, cg61, u15]
  have cg65 : (1)*a + (-6)*o + (-6)*g + (-7)*g1 + (4)*zd + (-4)*wp + (2)*zz + (-1)*k + (-4)*kr + (4)*loss + (6)*R + (2)*fw + (33)*x + (9)*Vv + (-2)*sc + (4)*ep + (-13)*az ≤ (-5:ℤ) := by
    clear * - cg65raw
    omega
  have cg66raw : 39*((1)*a + (-2)*h + (-8)*o + (-9)*g + (-13)*g1 + (4)*zd + (-4)*wp + (2)*m + (2)*yy + (2)*zz + (-2)*e2 + (-1)*th + (-7)*kr + (4)*loss + (12)*R + (-2)*fw + (50)*x + (12)*Vv + (-2)*sc + (2)*ep + (-17)*az) ≤ (-314:ℤ) := by linarith only [u10, u14, u1, cg60, u13, u19, u17, u20, cg63, u8, u6, u18, u9, u7, u4, u23, u11, u22, cg58, u3, u12, u21, u15]
  have cg66 : (1)*a + (-2)*h + (-8)*o + (-9)*g + (-13)*g1 + (4)*zd + (-4)*wp + (2)*m + (2)*yy + (2)*zz + (-2)*e2 + (-1)*th + (-7)*kr + (4)*loss + (12)*R + (-2)*fw + (50)*x + (12)*Vv + (-2)*sc + (2)*ep + (-17)*az ≤ (-9:ℤ) := by
    clear * - cg66raw
    omega
  have cg69raw : 2*((1)*a + (-3)*o + (-2)*g + (-15)*g1 + (1)*zd + (-1)*wp + (1)*m + (10)*zz + (1)*e2 + (-1)*th + (1)*k + (3)*loss + (16)*R + (-1)*fw + (34)*x + (1)*Vv + (1)*ep + (1)*chg + (-2)*az) ≤ (-3:ℤ) := by linarith only [u13, u7, u19, u8, u2, u11, cg49]
  have cg69 : (1)*a + (-3)*o + (-2)*g + (-15)*g1 + (1)*zd + (-1)*wp + (1)*m + (10)*zz + (1)*e2 + (-1)*th + (1)*k + (3)*loss + (16)*R + (-1)*fw + (34)*x + (1)*Vv + (1)*ep + (1)*chg + (-2)*az ≤ (-2:ℤ) := by
    clear * - cg69raw
    omega
  have cg70raw : 6*((2)*a + (-2)*h + (-15)*o + (-17)*g + (-19)*g1 + (9)*zd + (-7)*wp + (4)*m + (2)*yy + (-3)*e2 + (-2)*th + (-3)*k + (-13)*kr + (7)*loss + (17)*R + (-2)*fw + (89)*x + (26)*Vv + (-4)*sc + (7)*ep + (-35)*az) ≤ (-97:ℤ) := by linarith only [u13, u20, u8, u6, u9, u18, u12, u17, u10, u21, cg64, u23, cg58, u4, u5, cg60, cg66, u19, cg65, cg37, u14]
  have cg70 : (2)*a + (-2)*h + (-15)*o + (-17)*g + (-19)*g1 + (9)*zd + (-7)*wp + (4)*m + (2)*yy + (-3)*e2 + (-2)*th + (-3)*k + (-13)*kr + (7)*loss + (17)*R + (-2)*fw + (89)*x + (26)*Vv + (-4)*sc + (7)*ep + (-35)*az ≤ (-17:ℤ) := by
    clear * - cg70raw
    omega
  have cg72raw : 3*((-8)*g1 + (5)*zz + (-1)*th + (1)*k + (2)*loss + (8)*R + (17)*x) ≤ (-2:ℤ) := by linarith only [u15, u7, u23, u1, u16]
  have cg72 : (-8)*g1 + (5)*zz + (-1)*th + (1)*k + (2)*loss + (8)*R + (17)*x ≤ (-1:ℤ) := by
    clear * - cg72raw
    omega
  have cg74raw : 11*((3)*a + (-1)*h + (-16)*o + (-16)*g + (-26)*g1 + (10)*zd + (-10)*wp + (4)*m + (1)*yy + (4)*zz + (-4)*e2 + (-3)*th + (-1)*k + (-13)*kr + (9)*loss + (24)*R + (103)*x + (25)*Vv + (-5)*sc + (8)*ep + (-35)*az) ≤ (-200:ℤ) := by linarith only [cg49, u23, u9, u4, u1, u19, u20, cg70, cg64, u13, u17, u21, u14, u18, u11, cg69, u6, u12, u10, u2, u8]
  have cg74 : (3)*a + (-1)*h + (-16)*o + (-16)*g + (-26)*g1 + (10)*zd + (-10)*wp + (4)*m + (1)*yy + (4)*zz + (-4)*e2 + (-3)*th + (-1)*k + (-13)*kr + (9)*loss + (24)*R + (103)*x + (25)*Vv + (-5)*sc + (8)*ep + (-35)*az ≤ (-19:ℤ) := by
    clear * - cg74raw
    omega
  have cg75raw : 274*((1)*a + (-1)*h + (-8)*o + (-9)*g + (-11)*g1 + (3)*zd + (-4)*wp + (2)*m + (1)*yy + (5)*zz + (1)*e2 + (-1)*th + (1)*k + (-5)*kr + (3)*loss + (12)*R + (-1)*fw + (40)*x + (8)*Vv + (-2)*sc + (3)*ep + (-11)*az) ≤ (-1425:ℤ) := by linarith only [u13, u23, u2, u20, u17, u18, u9, u21, u6, cg60, u4, u16, u11, cg69, cg49, u12, u10, u19, u8, u1, cg74, u14]
  have cg75 : (1)*a + (-1)*h + (-8)*o + (-9)*g + (-11)*g1 + (3)*zd + (-4)*wp + (2)*m + (1)*yy + (5)*zz + (1)*e2 + (-1)*th + (1)*k + (-5)*kr + (3)*loss + (12)*R + (-1)*fw + (40)*x + (8)*Vv + (-2)*sc + (3)*ep + (-11)*az ≤ (-6:ℤ) := by
    clear * - cg75raw
    omega
  have cg76raw : 1512*((3)*a + (-3)*h + (-21)*o + (-24)*g + (-38)*g1 + (12)*zd + (-13)*wp + (4)*m + (3)*yy + (10)*zz + (-4)*e2 + (-3)*th + (-17)*kr + (14)*loss + (36)*R + (142)*x + (31)*Vv + (-6)*sc + (8)*ep + (-43)*az) ≤ (-36719:ℤ) := by linarith only [u13, u12, u8, u17, cg58, u9, u2, u18, u19, u6, u21, cg75, u23, cg66, u11, cg74, cg72, u15, u10, u14, u20]
  have cg76 : (3)*a + (-3)*h + (-21)*o + (-24)*g + (-38)*g1 + (12)*zd + (-13)*wp + (4)*m + (3)*yy + (10)*zz + (-4)*e2 + (-3)*th + (-17)*kr + (14)*loss + (36)*R + (142)*x + (31)*Vv + (-6)*sc + (8)*ep + (-43)*az ≤ (-25:ℤ) := by
    clear * - cg76raw
    omega
  have cg79raw : 292*((3)*a + (-2)*h + (-15)*o + (-16)*g + (-24)*g1 + (7)*zd + (-9)*wp + (4)*m + (2)*yy + (4)*zz + (-4)*e2 + (-3)*th + (-12)*kr + (8)*loss + (24)*R + (-2)*fw + (90)*x + (20)*Vv + (-4)*sc + (5)*ep + (-27)*az) ≤ (-5153:ℤ) := by linarith only [u17, u19, u12, u13, cg58, u18, u23, u6, u2, u15, u9, cg66, u8, u4, cg76, u20, cg70, u14, u21, u10, u11]
  have cg79 : (3)*a + (-2)*h + (-15)*o + (-16)*g + (-24)*g1 + (7)*zd + (-9)*wp + (4)*m + (2)*yy + (4)*zz + (-4)*e2 + (-3)*th + (-12)*kr + (8)*loss + (24)*R + (-2)*fw + (90)*x + (20)*Vv + (-4)*sc + (5)*ep + (-27)*az ≤ (-18:ℤ) := by
    clear * - cg79raw
    omega
  have cg80raw : 4*((3)*a + (-3)*h + (-20)*o + (-21)*g + (-30)*g1 + (10)*zd + (-11)*wp + (4)*m + (3)*yy + (4)*zz + (-5)*e2 + (-3)*th + (-2)*k + (-16)*kr + (11)*loss + (28)*R + (-3)*fw + (122)*x + (30)*Vv + (-5)*sc + (7)*ep + (-41)*az) ≤ (-93:ℤ) := by linarith only [u19, u12, u13, cg58, u18, u23, u6, u15, u9, cg66, u4, cg76, u20, cg70, u14, u21, u10, u11]
  have cg80 : (3)*a + (-3)*h + (-20)*o + (-21)*g + (-30)*g1 + (10)*zd + (-11)*wp + (4)*m + (3)*yy + (4)*zz + (-5)*e2 + (-3)*th + (-2)*k + (-16)*kr + (11)*loss + (28)*R + (-3)*fw + (122)*x + (30)*Vv + (-5)*sc + (7)*ep + (-41)*az ≤ (-24:ℤ) := by
    clear * - cg80raw
    omega
  have cg82raw : 2*((2)*a + (-2)*h + (-12)*o + (-15)*g + (-18)*g1 + (6)*zd + (-8)*wp + (4)*m + (2)*yy + (3)*zz + (-3)*e2 + (-2)*th + (-9)*kr + (6)*loss + (19)*R + (-1)*fw + (74)*x + (18)*Vv + (-4)*sc + (4)*ep + (-24)*az) ≤ (-27:ℤ) := by linarith only [u4, u20, u6, u11, cg75, cg79, cg58, u17, u12, u19, u10]
  have cg82 : (2)*a + (-2)*h + (-12)*o + (-15)*g + (-18)*g1 + (6)*zd + (-8)*wp + (4)*m + (2)*yy + (3)*zz + (-3)*e2 + (-2)*th + (-9)*kr + (6)*loss + (19)*R + (-1)*fw + (74)*x + (18)*Vv + (-4)*sc + (4)*ep + (-24)*az ≤ (-14:ℤ) := by
    clear * - cg82raw
    omega
  have cg83raw : 175*((3)*a + (-3)*h + (-14)*o + (-15)*g + (-26)*g1 + (7)*zd + (-7)*wp + (6)*m + (3)*yy + (7)*zz + (-1)*e2 + (-5)*th + (-10)*kr + (8)*loss + (28)*R + (-3)*fw + (92)*x + (20)*Vv + (-4)*sc + (3)*ep + (-28)*az) ≤ (-2853:ℤ) := by linarith only [u9, u17, u19, u13, cg72, u4, u6, u2, u10, u20, u8, u23, u12, u18, u14, cg66, u0, u21, cg82, u11, u16]
  have cg83 : (3)*a + (-3)*h + (-14)*o + (-15)*g + (-26)*g1 + (7)*zd + (-7)*wp + (6)*m + (3)*yy + (7)*zz + (-1)*e2 + (-5)*th + (-10)*kr + (8)*loss + (28)*R + (-3)*fw + (92)*x + (20)*Vv + (-4)*sc + (3)*ep + (-28)*az ≤ (-17:ℤ) := by
    clear * - cg83raw
    omega
  have cg85raw : 16*((1)*a + (-2)*h + (-7)*o + (-11)*g + (-15)*g1 + (5)*zd + (-8)*wp + (2)*m + (2)*yy + (1)*zz + (-4)*e2 + (-2)*th + (-8)*kr + (6)*loss + (14)*R + (1)*fw + (60)*x + (14)*Vv + (-3)*sc + (4)*ep + (-20)*az) ≤ (-201:ℤ) := by linarith only [u11, u23, u2, u6, cg82, u18, u21, u20, u10, u13, u17, cg58, cg74, u14, u5, u12, u9, u8, u19, u15, u4]
  have cg85 : (1)*a + (-2)*h + (-7)*o + (-11)*g + (-15)*g1 + (5)*zd + (-8)*wp + (2)*m + (2)*yy + (1)*zz + (-4)*e2 + (-2)*th + (-8)*kr + (6)*loss + (14)*R + (1)*fw + (60)*x + (14)*Vv + (-3)*sc + (4)*ep + (-20)*az ≤ (-13:ℤ) := by
    clear * - cg85raw
    omega
  have cg87raw : 3*((2)*a + (-6)*h + (-19)*o + (-22)*g + (-34)*g1 + (11)*zd + (-13)*wp + (5)*m + (6)*yy + (6)*zz + (-4)*e2 + (-5)*th + (-1)*k + (-16)*kr + (12)*loss + (32)*R + (-3)*fw + (131)*x + (31)*Vv + (-6)*sc + (7)*ep + (-44)*az) ≤ (-73:ℤ) := by linarith only [u2, u22, u12, cg85, u23, u11, u16, cg80, u8, u13, u20, u17, u9, u21, u18, u3, u4, u15, u19, u6, cg82, cg66]
  have cg87 : (2)*a + (-6)*h + (-19)*o + (-22)*g + (-34)*g1 + (11)*zd + (-13)*wp + (5)*m + (6)*yy + (6)*zz + (-4)*e2 + (-5)*th + (-1)*k + (-16)*kr + (12)*loss + (32)*R + (-3)*fw + (131)*x + (31)*Vv + (-6)*sc + (7)*ep + (-44)*az ≤ (-25:ℤ) := by
    clear * - cg87raw
    omega
  have cg90raw : 43*((1)*a + (-5)*h + (-18)*o + (-23)*g + (-30)*g1 + (9)*zd + (-14)*wp + (4)*m + (5)*yy + (7)*zz + (-5)*e2 + (-3)*th + (-1)*k + (-14)*kr + (10)*loss + (27)*R + (-3)*fw + (114)*x + (24)*Vv + (-4)*sc + (7)*ep + (-35)*az) ≤ (-952:ℤ) := by linarith only [u4, u8, u13, u9, u19, u18, u10, u23, u21, u20, cg85, u6, u12, u14, u17, cg75, u2, u11, u16, cg87]
  have cg90 : (1)*a + (-5)*h + (-18)*o + (-23)*g + (-30)*g1 + (9)*zd + (-14)*wp + (4)*m + (5)*yy + (7)*zz + (-5)*e2 + (-3)*th + (-1)*k + (-14)*kr + (10)*loss + (27)*R + (-3)*fw + (114)*x + (24)*Vv + (-4)*sc + (7)*ep + (-35)*az ≤ (-23:ℤ) := by
    clear * - cg90raw
    omega
  have cg91raw : 339*((3)*a + (-3)*h + (-16)*o + (-19)*g + (-46)*g1 + (10)*zd + (-13)*wp + (4)*m + (3)*yy + (17)*zz + (-3)*e2 + (-3)*th + (3)*k + (-14)*kr + (15)*loss + (47)*R + (1)*fw + (151)*x + (27)*Vv + (-6)*sc + (5)*ep + (1)*chg + (-37)*az) ≤ (-7549:ℤ) := by linarith only [u19, u6, u9, u21, u10, u0, u18, u8, u13, u11, u14, u12, cg83, u4, u23, cg85, u2, u15, u17, u7, u20, u1]
  have cg91 : (3)*a + (-3)*h + (-16)*o + (-19)*g + (-46)*g1 + (10)*zd + (-13)*wp + (4)*m + (3)*yy + (17)*zz + (-3)*e2 + (-3)*th + (3)*k + (-14)*kr + (15)*loss + (47)*R + (1)*fw + (151)*x + (27)*Vv + (-6)*sc + (5)*ep + (1)*chg + (-37)*az ≤ (-23:ℤ) := by
    clear * - cg91raw
    omega
  have cg94raw : 137*((4)*a + (-3)*h + (-19)*o + (-22)*g + (-48)*g1 + (11)*zd + (-16)*wp + (4)*m + (3)*yy + (18)*zz + (-4)*e2 + (-3)*th + (2)*k + (-15)*kr + (17)*loss + (49)*R + (2)*fw + (164)*x + (30)*Vv + (-6)*sc + (5)*ep + (-42)*az) ≤ (-3442:ℤ) := by linarith only [u6, u1, u17, u12, u23, u10, u15, u20, u14, cg85, u0, u8, u9, cg58, u19, u21, u4, cg91, u18, cg83, u11]
  have cg94 : (4)*a + (-3)*h + (-19)*o + (-22)*g + (-48)*g1 + (11)*zd + (-16)*wp + (4)*m + (3)*yy + (18)*zz + (-4)*e2 + (-3)*th + (2)*k + (-15)*kr + (17)*loss + (49)*R + (2)*fw + (164)*x + (30)*Vv + (-6)*sc + (5)*ep + (-42)*az ≤ (-26:ℤ) := by
    clear * - cg94raw
    omega
  have cg96raw : 112*((1)*a + (-4)*h + (-15)*o + (-19)*g + (-34)*g1 + (9)*zd + (-13)*wp + (3)*m + (4)*yy + (9)*zz + (-5)*e2 + (-2)*th + (-13)*kr + (11)*loss + (31)*R + (-2)*fw + (122)*x + (26)*Vv + (-5)*sc + (5)*ep + (-36)*az) ≤ (-2363:ℤ) := by linarith only [u18, u13, u17, u6, u23, u19, u14, cg80, u9, u15, u12, cg82, cg58, u21, u11, u8, u4, u20, u10, cg94, cg90]
  have cg96 : (1)*a + (-4)*h + (-15)*o + (-19)*g + (-34)*g1 + (9)*zd + (-13)*wp + (3)*m + (4)*yy + (9)*zz + (-5)*e2 + (-2)*th + (-13)*kr + (11)*loss + (31)*R + (-2)*fw + (122)*x + (26)*Vv + (-5)*sc + (5)*ep + (-36)*az ≤ (-22:ℤ) := by
    clear * - cg96raw
    omega
  have cg102raw : 645*((1)*a + (-4)*h + (-14)*o + (-21)*g + (-34)*g1 + (9)*zd + (-13)*wp + (4)*m + (4)*yy + (9)*zz + (-6)*e2 + (-3)*th + (-2)*k + (-11)*kr + (12)*loss + (32)*R + (-1)*fw + (122)*x + (25)*Vv + (-4)*sc + (5)*ep + (-34)*az) ≤ (-14254:ℤ) := by linarith only [u23, u20, u17, u15, u6, u13, u18, u14, u9, u12, u2, cg72, u21, u8, u19, u11, u10, cg96, cg58, cg37, u16]
  have cg102 : (1)*a + (-4)*h + (-14)*o + (-21)*g + (-34)*g1 + (9)*zd + (-13)*wp + (4)*m + (4)*yy + (9)*zz + (-6)*e2 + (-3)*th + (-2)*k + (-11)*kr + (12)*loss + (32)*R + (-1)*fw + (122)*x + (25)*Vv + (-4)*sc + (5)*ep + (-34)*az ≤ (-23:ℤ) := by
    clear * - cg102raw
    omega
  have cg105raw : 44*((1)*a + (-2)*h + (-9)*o + (-12)*g + (-17)*g1 + (5)*zd + (-8)*wp + (3)*m + (2)*yy + (3)*zz + (-3)*e2 + (-2)*th + (1)*k + (-8)*kr + (6)*loss + (17)*R + (66)*x + (15)*Vv + (-4)*sc + (3)*ep + (-21)*az) ≤ (-579:ℤ) := by linarith only [cg96, u23, u17, u6, u13, u20, u18, cg82, u8, u21, u12, cg102, u2, cg58, u4, u9, u11, u10]
  have cg105 : (1)*a + (-2)*h + (-9)*o + (-12)*g + (-17)*g1 + (5)*zd + (-8)*wp + (3)*m + (2)*yy + (3)*zz + (-3)*e2 + (-2)*th + (1)*k + (-8)*kr + (6)*loss + (17)*R + (66)*x + (15)*Vv + (-4)*sc + (3)*ep + (-21)*az ≤ (-14:ℤ) := by
    clear * - cg105raw
    omega
  have cg107raw : 304*((1)*a + (-5)*o + (-5)*g + (-3)*g1 + (4)*zd + (-3)*wp + (2)*m + (1)*e2 + (-1)*th + (-2)*k + (-4)*kr + (2)*loss + (3)*R + (1)*fw + (26)*x + (10)*Vv + (-1)*sc + (2)*ep + (-12)*az) ≤ (-1221:ℤ) := by linarith only [u7, u9, u14, u1, u19, u6, u23, u5, u13, u18, u12, u10, u4, u8, u17, u20, cg37, cg105, u2, u11, u21, u0]
  have cg107 : (1)*a + (-5)*o + (-5)*g + (-3)*g1 + (4)*zd + (-3)*wp + (2)*m + (1)*e2 + (-1)*th + (-2)*k + (-4)*kr + (2)*loss + (3)*R + (1)*fw + (26)*x + (10)*Vv + (-1)*sc + (2)*ep + (-12)*az ≤ (-5:ℤ) := by
    clear * - cg107raw
    omega
  have cg111raw : 3*((1)*a + (-1)*h + (-6)*o + (-8)*g + (-16)*g1 + (3)*zd + (-5)*wp + (1)*m + (1)*yy + (4)*zz + (-3)*e2 + (-2)*th + (1)*k + (-6)*kr + (6)*loss + (16)*R + (55)*x + (10)*Vv + (-2)*sc + (2)*ep + (-14)*az) ≤ (-32:ℤ) := by linarith only [u21, u23, u17, cg105, u18, u9, u13, u4, cg72, u16, u15]
  have cg111 : (1)*a + (-1)*h + (-6)*o + (-8)*g + (-16)*g1 + (3)*zd + (-5)*wp + (1)*m + (1)*yy + (4)*zz + (-3)*e2 + (-2)*th + (1)*k + (-6)*kr + (6)*loss + (16)*R + (55)*x + (10)*Vv + (-2)*sc + (2)*ep + (-14)*az ≤ (-11:ℤ) := by
    clear * - cg111raw
    omega
  have cg113raw : 4*((-2)*h + (-5)*o + (-8)*g + (-13)*g1 + (3)*zd + (-4)*wp + (1)*m + (2)*yy + (1)*zz + (-3)*e2 + (-1)*th + (-5)*kr + (4)*loss + (12)*R + (-2)*fw + (46)*x + (10)*Vv + (-2)*sc + (2)*ep + (-14)*az) ≤ (-41:ℤ) := by linarith only [u12, u21, cg105, u3, u14, u13, cg111, u9, u23, u18, u17, u10, u15, u19, u22, u4]
  have cg113 : (-2)*h + (-5)*o + (-8)*g + (-13)*g1 + (3)*zd + (-4)*wp + (1)*m + (2)*yy + (1)*zz + (-3)*e2 + (-1)*th + (-5)*kr + (4)*loss + (12)*R + (-2)*fw + (46)*x + (10)*Vv + (-2)*sc + (2)*ep + (-14)*az ≤ (-11:ℤ) := by
    clear * - cg113raw
    omega
  have cg114raw : 2*((-1)*h + (-2)*o + (-3)*g + (-8)*g1 + (1)*zd + (-2)*wp + (1)*yy + (1)*zz + (-2)*e2 + (-1)*th + (-2)*kr + (3)*loss + (7)*R + (27)*x + (5)*Vv + (-1)*sc + (1)*ep + (-7)*az) ≤ (-11:ℤ) := by linarith only [u21, u3, u13, cg111, u23, u20, u17, u19, u22, u4]
  have cg114 : (-1)*h + (-2)*o + (-3)*g + (-8)*g1 + (1)*zd + (-2)*wp + (1)*yy + (1)*zz + (-2)*e2 + (-1)*th + (-2)*kr + (3)*loss + (7)*R + (27)*x + (5)*Vv + (-1)*sc + (1)*ep + (-7)*az ≤ (-6:ℤ) := by
    clear * - cg114raw
    omega
  have cg115raw : 2*((-1)*h + (-6)*o + (-7)*g + (-8)*g1 + (3)*zd + (-4)*wp + (1)*yy + (1)*zz + (-1)*k + (-4)*kr + (3)*loss + (6)*R + (-1)*fw + (33)*x + (8)*Vv + (-1)*sc + (2)*ep + (-11)*az) ≤ (-17:ℤ) := by linarith only [u10, u17, cg107, u15, u23, u12, u2, u14, u19, u6, cg113, u8]
  have cg115 : (-1)*h + (-6)*o + (-7)*g + (-8)*g1 + (3)*zd + (-4)*wp + (1)*yy + (1)*zz + (-1)*k + (-4)*kr + (3)*loss + (6)*R + (-1)*fw + (33)*x + (8)*Vv + (-1)*sc + (2)*ep + (-11)*az ≤ (-9:ℤ) := by
    clear * - cg115raw
    omega
  have cg117raw : 2*((-16)*g1 + (-1)*m + (10)*zz + (2)*k + (4)*loss + (16)*R + (34)*x + (1)*chg) ≤ (-3:ℤ) := by linarith only [cg72, u15, u23, u7]
  have cg117 : (-16)*g1 + (-1)*m + (10)*zz + (2)*k + (4)*loss + (16)*R + (34)*x + (1)*chg ≤ (-2:ℤ) := by
    clear * - cg117raw
    omega
  have cg118raw : 21*((1)*a + (-1)*h + (-7)*o + (-7)*g + (-30)*g1 + (2)*zd + (-5)*wp + (1)*yy + (12)*zz + (-3)*e2 + (-2)*th + (1)*k + (-3)*kr + (8)*loss + (28)*R + (-2)*fw + (80)*x + (8)*Vv + (-1)*sc + (2)*ep + (-12)*az) ≤ (-281:ℤ) := by linarith only [u21, u4, u13, u1, u18, u17, u12, cg115, u8, u23, u14, u2, u20, u6, cg117, u9, cg113, cg114, u10, cg72, u19, u11]
  have cg118 : (1)*a + (-1)*h + (-7)*o + (-7)*g + (-30)*g1 + (2)*zd + (-5)*wp + (1)*yy + (12)*zz + (-3)*e2 + (-2)*th + (1)*k + (-3)*kr + (8)*loss + (28)*R + (-2)*fw + (80)*x + (8)*Vv + (-1)*sc + (2)*ep + (-12)*az ≤ (-14:ℤ) := by
    clear * - cg118raw
    omega
  have cg119raw : 7*((1)*a + (-1)*h + (-5)*o + (-7)*g + (-27)*g1 + (2)*zd + (-5)*wp + (1)*yy + (12)*zz + (-2)*e2 + (-2)*th + (1)*k + (-3)*kr + (8)*loss + (26)*R + (70)*x + (5)*Vv + (2)*ep + (-8)*az) ≤ (-87:ℤ) := by linarith only [u4, u13, u1, u18, u17, u12, cg115, u8, u23, u2, u20, u6, cg117, u9, cg114, u10, cg72, u19, u11]
  have cg119 : (1)*a + (-1)*h + (-5)*o + (-7)*g + (-27)*g1 + (2)*zd + (-5)*wp + (1)*yy + (12)*zz + (-2)*e2 + (-2)*th + (1)*k + (-3)*kr + (8)*loss + (26)*R + (70)*x + (5)*Vv + (2)*ep + (-8)*az ≤ (-13:ℤ) := by
    clear * - cg119raw
    omega
  have cg120raw : 17*((-2)*h + (-8)*o + (-10)*g + (-14)*g1 + (3)*zd + (-7)*wp + (1)*m + (2)*yy + (3)*zz + (-2)*e2 + (-1)*th + (-7)*kr + (5)*loss + (11)*R + (-1)*fw + (51)*x + (9)*Vv + (-1)*sc + (1)*ep + (-13)*az) ≤ (-226:ℤ) := by linarith only [u18, u3, cg114, u21, u6, u14, u20, u12, u0, u10, cg115, u23, u13, u8, u2, u22, u4, u16, u11]
  have cg120 : (-2)*h + (-8)*o + (-10)*g + (-14)*g1 + (3)*zd + (-7)*wp + (1)*m + (2)*yy + (3)*zz + (-2)*e2 + (-1)*th + (-7)*kr + (5)*loss + (11)*R + (-1)*fw + (51)*x + (9)*Vv + (-1)*sc + (1)*ep + (-13)*az ≤ (-14:ℤ) := by
    clear * - cg120raw
    omega
  have cg121raw : 10*((2)*a + (-2)*h + (-18)*o + (-20)*g + (-59)*g1 + (7)*zd + (-13)*wp + (1)*m + (2)*yy + (23)*zz + (-5)*e2 + (-4)*th + (-8)*kr + (18)*loss + (53)*R + (-2)*fw + (164)*x + (18)*Vv + (-1)*sc + (4)*ep + (-28)*az) ≤ (-323:ℤ) := by linarith only [u4, u10, u18, u14, cg120, u9, u12, u11, u19, u21, cg118, u13, u20, u23, u16, u8, cg119, u17, u0, cg115]
  have cg121 : (2)*a + (-2)*h + (-18)*o + (-20)*g + (-59)*g1 + (7)*zd + (-13)*wp + (1)*m + (2)*yy + (23)*zz + (-5)*e2 + (-4)*th + (-8)*kr + (18)*loss + (53)*R + (-2)*fw + (164)*x + (18)*Vv + (-1)*sc + (4)*ep + (-28)*az ≤ (-33:ℤ) := by
    clear * - cg121raw
    omega
  have cg122raw : 24*((-1)*a + (-3)*h + (-14)*o + (-18)*g + (-32)*g1 + (5)*zd + (-12)*wp + (3)*yy + (11)*zz + (-2)*e2 + (-1)*k + (-9)*kr + (11)*loss + (25)*R + (-1)*fw + (105)*x + (16)*Vv + (-1)*sc + (2)*ep + (-23)*az) ≤ (-577:ℤ) := by linarith only [u14, u18, u12, u13, cg120, u9, u8, u23, u17, u20, u15, u21, u4, cg115, u10, u19, u0, cg121, u16]
  have cg122 : (-1)*a + (-3)*h + (-14)*o + (-18)*g + (-32)*g1 + (5)*zd + (-12)*wp + (3)*yy + (11)*zz + (-2)*e2 + (-1)*k + (-9)*kr + (11)*loss + (25)*R + (-1)*fw + (105)*x + (16)*Vv + (-1)*sc + (2)*ep + (-23)*az ≤ (-25:ℤ) := by
    clear * - cg122raw
    omega
  have cg123raw : 71*((1)*a + (-1)*h + (-14)*o + (-12)*g + (-24)*g1 + (5)*zd + (-9)*wp + (1)*yy + (8)*zz + (-2)*th + (-2)*k + (-7)*kr + (8)*loss + (20)*R + (-3)*fw + (83)*x + (15)*Vv + (-1)*sc + (3)*ep + (-20)*az) ≤ (-1353:ℤ) := by linarith only [u21, cg107, u8, u23, u19, u10, cg115, u14, u16, u9, u18, u20, u4, u13, u11, u12, cg119, u15, cg122, u17]
  have cg123 : (1)*a + (-1)*h + (-14)*o + (-12)*g + (-24)*g1 + (5)*zd + (-9)*wp + (1)*yy + (8)*zz + (-2)*th + (-2)*k + (-7)*kr + (8)*loss + (20)*R + (-3)*fw + (83)*x + (15)*Vv + (-1)*sc + (3)*ep + (-20)*az ≤ (-20:ℤ) := by
    clear * - cg123raw
    omega
  have cg124raw : 9*((-2)*h + (-16)*o + (-17)*g + (-27)*g1 + (6)*zd + (-12)*wp + (-1)*m + (2)*yy + (7)*zz + (-3)*e2 + (-1)*th + (-3)*k + (-8)*kr + (10)*loss + (20)*R + (-3)*fw + (97)*x + (18)*Vv + (-1)*sc + (3)*ep + (-25)*az) ≤ (-215:ℤ) := by linarith only [u23, u20, u17, u3, u13, u19, u12, u14, u18, u10, u4, u9, u21, u16, u2, u6, cg120, cg123, u11, u8, u15, u22]
  have cg124 : (-2)*h + (-16)*o + (-17)*g + (-27)*g1 + (6)*zd + (-12)*wp + (-1)*m + (2)*yy + (7)*zz + (-3)*e2 + (-1)*th + (-3)*k + (-8)*kr + (10)*loss + (20)*R + (-3)*fw + (97)*x + (18)*Vv + (-1)*sc + (3)*ep + (-25)*az ≤ (-24:ℤ) := by
    clear * - cg124raw
    omega
  have cg125raw : 4*((3)*a + (-8)*o + (-11)*g + (-31)*g1 + (4)*zd + (-7)*wp + (1)*m + (13)*zz + (-3)*e2 + (-3)*th + (-3)*kr + (11)*loss + (31)*R + (3)*fw + (88)*x + (10)*Vv + (-1)*sc + (3)*ep + (-15)*az) ≤ (-61:ℤ) := by linarith only [u21, u13, u9, u4, u10, u18, u16, u17, cg107, u6, u23, u14, u15, u20, u19, u8, u11, u2, u12, cg72, cg119]
  have cg125 : (3)*a + (-8)*o + (-11)*g + (-31)*g1 + (4)*zd + (-7)*wp + (1)*m + (13)*zz + (-3)*e2 + (-3)*th + (-3)*kr + (11)*loss + (31)*R + (3)*fw + (88)*x + (10)*Vv + (-1)*sc + (3)*ep + (-15)*az ≤ (-16:ℤ) := by
    clear * - cg125raw
    omega
  have cg126raw : 3*((-3)*h + (-15)*o + (-18)*g + (-27)*g1 + (5)*zd + (-10)*wp + (1)*m + (3)*yy + (9)*zz + (-2)*th + (-2)*k + (-11)*kr + (10)*loss + (23)*R + (-3)*fw + (95)*x + (16)*Vv + (3)*ep + (-22)*az) ≤ (-74:ℤ) := by linarith only [u19, cg123, u12, cg124, u8, u4, cg120, u14, u21, u17, u11, u6, u13, u2, u23, u20, u10, cg115, u16, u18, u9]
  have cg126 : (-3)*h + (-15)*o + (-18)*g + (-27)*g1 + (5)*zd + (-10)*wp + (1)*m + (3)*yy + (9)*zz + (-2)*th + (-2)*k + (-11)*kr + (10)*loss + (23)*R + (-3)*fw + (95)*x + (16)*Vv + (3)*ep + (-22)*az ≤ (-25:ℤ) := by
    clear * - cg126raw
    omega
  have cg127raw : 205*((1)*a + (-5)*o + (-4)*g + (-7)*g1 + (3)*zd + (-4)*wp + (2)*m + (3)*zz + (2)*e2 + (-3)*th + (-1)*k + (-3)*kr + (4)*loss + (7)*R + (2)*fw + (28)*x + (5)*Vv + (1)*ep + (-7)*az) ≤ (-1577:ℤ) := by linarith only [u19, u6, u9, u21, u23, u12, cg107, u13, u8, u11, u17, u18, u16, u0, cg123, u2, u10, u20, u14, u4, cg125]
  have cg127 : (1)*a + (-5)*o + (-4)*g + (-7)*g1 + (3)*zd + (-4)*wp + (2)*m + (3)*zz + (2)*e2 + (-3)*th + (-1)*k + (-3)*kr + (4)*loss + (7)*R + (2)*fw + (28)*x + (5)*Vv + (1)*ep + (-7)*az ≤ (-8:ℤ) := by
    clear * - cg127raw
    omega
  have cg128raw : 3*((1)*a + (-2)*h + (-11)*o + (-10)*g + (-17)*g1 + (3)*zd + (-7)*wp + (2)*yy + (6)*zz + (1)*e2 + (-2)*th + (-1)*k + (-7)*kr + (6)*loss + (15)*R + (-3)*fw + (59)*x + (10)*Vv + (2)*ep + (-14)*az) ≤ (-44:ℤ) := by linarith only [u8, u4, u3, cg123, u23, u21, u13, u12, u19, u16, u22, u17, u10, cg126, u18, u14, u15]
  have cg128 : (1)*a + (-2)*h + (-11)*o + (-10)*g + (-17)*g1 + (3)*zd + (-7)*wp + (2)*yy + (6)*zz + (1)*e2 + (-2)*th + (-1)*k + (-7)*kr + (6)*loss + (15)*R + (-3)*fw + (59)*x + (10)*Vv + (2)*ep + (-14)*az ≤ (-15:ℤ) := by
    clear * - cg128raw
    omega
  have cg129raw : 2*((1)*a + (-3)*h + (-18)*o + (-19)*g + (-33)*g1 + (7)*zd + (-13)*wp + (1)*m + (3)*yy + (10)*zz + (-4)*th + (-3)*k + (-12)*kr + (12)*loss + (29)*R + (-4)*fw + (120)*x + (23)*Vv + (-1)*sc + (4)*ep + (-31)*az) ≤ (-59:ℤ) := by linarith only [u20, u2, u4, cg123, u23, u6, u13, u9, u12, u19, u16, u10, cg126, u18, u11, u14, u15]
  have cg129 : (1)*a + (-3)*h + (-18)*o + (-19)*g + (-33)*g1 + (7)*zd + (-13)*wp + (1)*m + (3)*yy + (10)*zz + (-4)*th + (-3)*k + (-12)*kr + (12)*loss + (29)*R + (-4)*fw + (120)*x + (23)*Vv + (-1)*sc + (4)*ep + (-31)*az ≤ (-30:ℤ) := by
    clear * - cg129raw
    omega
  have cg130raw : 13*((-3)*h + (-18)*o + (-20)*g + (-32)*g1 + (6)*zd + (-13)*wp + (-1)*m + (3)*yy + (11)*zz + (2)*e2 + (-1)*th + (-1)*k + (-13)*kr + (13)*loss + (26)*R + (-2)*fw + (109)*x + (19)*Vv + (-1)*sc + (2)*ep + (-26)*az) ≤ (-367:ℤ) := by linarith only [u23, u6, u14, cg129, u0, u4, u16, u10, u20, u12, u11, u15, u13, u17, u8, u19, cg128, u9, u18, u2, u21]
  have cg130 : (-3)*h + (-18)*o + (-20)*g + (-32)*g1 + (6)*zd + (-13)*wp + (-1)*m + (3)*yy + (11)*zz + (2)*e2 + (-1)*th + (-1)*k + (-13)*kr + (13)*loss + (26)*R + (-2)*fw + (109)*x + (19)*Vv + (-1)*sc + (2)*ep + (-26)*az ≤ (-29:ℤ) := by
    clear * - cg130raw
    omega
  have cg133raw : 4*((1)*a + (-2)*h + (-16)*o + (-15)*g + (-34)*g1 + (7)*zd + (-13)*wp + (2)*yy + (11)*zz + (-5)*th + (-1)*k + (-11)*kr + (13)*loss + (30)*R + (-2)*fw + (115)*x + (20)*Vv + (-2)*sc + (4)*ep + (-27)*az) ≤ (-113:ℤ) := by linarith only [u9, u12, u6, u21, u11, u20, cg129, cg125, u13, u17, u18, u4, u2, cg123, u16, u23, u14, u19, u10, u15]
  have cg133 : (1)*a + (-2)*h + (-16)*o + (-15)*g + (-34)*g1 + (7)*zd + (-13)*wp + (2)*yy + (11)*zz + (-5)*th + (-1)*k + (-11)*kr + (13)*loss + (30)*R + (-2)*fw + (115)*x + (20)*Vv + (-2)*sc + (4)*ep + (-27)*az ≤ (-29:ℤ) := by
    clear * - cg133raw
    omega
  have cg135raw : 130*((-2)*h + (-4)*o + (-4)*g + (-11)*g1 + (1)*zd + (-4)*wp + (2)*yy + (4)*zz + (1)*e2 + (-2)*th + (-2)*kr + (4)*loss + (11)*R + (-1)*fw + (35)*x + (5)*Vv + (-1)*sc + (1)*ep + (-7)*az) ≤ (-1083:ℤ) := by linarith only [cg72, u3, u19, u6, u8, u12, u18, u1, u10, u2, u13, u9, u4, u23, u21, u22, u14, u20, cg130, cg117, cg133, u17, u11]
  have cg135 : (-2)*h + (-4)*o + (-4)*g + (-11)*g1 + (1)*zd + (-4)*wp + (2)*yy + (4)*zz + (1)*e2 + (-2)*th + (-2)*kr + (4)*loss + (11)*R + (-1)*fw + (35)*x + (5)*Vv + (-1)*sc + (1)*ep + (-7)*az ≤ (-9:ℤ) := by
    clear * - cg135raw
    omega
  have cg136raw : 106*((1)*a + (-1)*h + (-17)*o + (-16)*g + (-28)*g1 + (7)*zd + (-13)*wp + (1)*m + (1)*yy + (10)*zz + (1)*e2 + (-4)*th + (-1)*k + (-12)*kr + (12)*loss + (23)*R + (98)*x + (17)*Vv + (-1)*sc + (3)*ep + (-23)*az) ≤ (-2717:ℤ) := by linarith only [u8, u17, u9, u20, u10, u16, u4, u13, u19, u6, u18, u14, u12, u23, cg133, u11, cg127, cg107, u2, u21, cg130]
  have cg136 : (1)*a + (-1)*h + (-17)*o + (-16)*g + (-28)*g1 + (7)*zd + (-13)*wp + (1)*m + (1)*yy + (10)*zz + (1)*e2 + (-4)*th + (-1)*k + (-12)*kr + (12)*loss + (23)*R + (98)*x + (17)*Vv + (-1)*sc + (3)*ep + (-23)*az ≤ (-26:ℤ) := by
    clear * - cg136raw
    omega
  have cg137raw : 17*((1)*a + (-2)*h + (-20)*o + (-19)*g + (-38)*g1 + (8)*zd + (-17)*wp + (2)*yy + (13)*zz + (-1)*e2 + (-5)*th + (-15)*kr + (15)*loss + (32)*R + (-2)*fw + (127)*x + (21)*Vv + (-2)*sc + (4)*ep + (-29)*az) ≤ (-557:ℤ) := by linarith only [u9, u8, u17, u14, u6, u12, u19, u21, cg133, u23, u10, u4, u20, u13, u2, cg130, u16, u18, u11, cg136, u15]
  have cg137 : (1)*a + (-2)*h + (-20)*o + (-19)*g + (-38)*g1 + (8)*zd + (-17)*wp + (2)*yy + (13)*zz + (-1)*e2 + (-5)*th + (-15)*kr + (15)*loss + (32)*R + (-2)*fw + (127)*x + (21)*Vv + (-2)*sc + (4)*ep + (-29)*az ≤ (-33:ℤ) := by
    clear * - cg137raw
    omega
  have cg139raw : 16*((1)*a + (-1)*h + (-17)*o + (-16)*g + (-29)*g1 + (8)*zd + (-14)*wp + (1)*m + (1)*yy + (9)*zz + (-1)*e2 + (-5)*th + (-2)*k + (-11)*kr + (12)*loss + (23)*R + (107)*x + (21)*Vv + (-2)*sc + (4)*ep + (-28)*az) ≤ (-421:ℤ) := by linarith only [u18, u17, u13, u9, u23, cg133, u12, u21, u20, cg107, u6, cg137, u10, u2, u19, cg127, u16]
  have cg139 : (1)*a + (-1)*h + (-17)*o + (-16)*g + (-29)*g1 + (8)*zd + (-14)*wp + (1)*m + (1)*yy + (9)*zz + (-1)*e2 + (-5)*th + (-2)*k + (-11)*kr + (12)*loss + (23)*R + (107)*x + (21)*Vv + (-2)*sc + (4)*ep + (-28)*az ≤ (-27:ℤ) := by
    clear * - cg139raw
    omega
  have cg141raw : 41*((1)*a + (-4)*h + (-21)*o + (-20)*g + (-47)*g1 + (8)*zd + (-19)*wp + (4)*yy + (15)*zz + (-1)*e2 + (-8)*th + (-2)*k + (-14)*kr + (18)*loss + (42)*R + (-4)*fw + (156)*x + (25)*Vv + (-2)*sc + (5)*ep + (-34)*az) ≤ (-1686:ℤ) := by linarith only [u8, u20, u15, u11, u14, u6, u17, u16, u18, u13, u19, cg139, u4, cg130, u10, u9, u23, cg133, u12, cg135]
  have cg141 : (1)*a + (-4)*h + (-21)*o + (-20)*g + (-47)*g1 + (8)*zd + (-19)*wp + (4)*yy + (15)*zz + (-1)*e2 + (-8)*th + (-2)*k + (-14)*kr + (18)*loss + (42)*R + (-4)*fw + (156)*x + (25)*Vv + (-2)*sc + (5)*ep + (-34)*az ≤ (-42:ℤ) := by
    clear * - cg141raw
    omega
  have cg142raw : 41*((-1)*h + (-6)*o + (-6)*g + (-9)*g1 + (4)*zd + (-6)*wp + (3)*m + (1)*yy + (5)*zz + (2)*e2 + (-4)*th + (-2)*k + (-3)*kr + (4)*loss + (9)*R + (41)*x + (8)*Vv + (-10)*az) ≤ (-376:ℤ) := by linarith only [u19, u20, u11, u4, cg72, u6, u9, u21, u10, u17, u16, u8, cg139, u18, u14, u12, u23, u13, u2, u0, cg127]
  have cg142 : (-1)*h + (-6)*o + (-6)*g + (-9)*g1 + (4)*zd + (-6)*wp + (3)*m + (1)*yy + (5)*zz + (2)*e2 + (-4)*th + (-2)*k + (-3)*kr + (4)*loss + (9)*R + (41)*x + (8)*Vv + (-10)*az ≤ (-10:ℤ) := by
    clear * - cg142raw
    omega
  have cg144raw : 3*((1)*a + (-2)*h + (-15)*o + (-15)*g + (-28)*g1 + (7)*zd + (-13)*wp + (2)*m + (2)*yy + (10)*zz + (1)*e2 + (-6)*th + (-2)*k + (-10)*kr + (12)*loss + (25)*R + (101)*x + (18)*Vv + (-1)*sc + (3)*ep + (-24)*az) ≤ (-79:ℤ) := by linarith only [cg141, u20, u13, cg142, u19, u14, cg139, u18, u17, u16, u21, u11]
  have cg144 : (1)*a + (-2)*h + (-15)*o + (-15)*g + (-28)*g1 + (7)*zd + (-13)*wp + (2)*m + (2)*yy + (10)*zz + (1)*e2 + (-6)*th + (-2)*k + (-10)*kr + (12)*loss + (25)*R + (101)*x + (18)*Vv + (-1)*sc + (3)*ep + (-24)*az ≤ (-27:ℤ) := by
    clear * - cg144raw
    omega
  have cg145raw : 7*((-2)*h + (-11)*o + (-13)*g + (-26)*g1 + (5)*zd + (-10)*wp + (3)*m + (2)*yy + (11)*zz + (-6)*th + (-1)*k + (-7)*kr + (10)*loss + (24)*R + (-1)*fw + (88)*x + (14)*Vv + (-1)*sc + (-18)*az) ≤ (-141:ℤ) := by linarith only [u13, u20, u18, u23, u17, u8, u19, u9, cg144, cg72, u16, u15, u14, u4, u0, cg142]
  have cg145 : (-2)*h + (-11)*o + (-13)*g + (-26)*g1 + (5)*zd + (-10)*wp + (3)*m + (2)*yy + (11)*zz + (-6)*th + (-1)*k + (-7)*kr + (10)*loss + (24)*R + (-1)*fw + (88)*x + (14)*Vv + (-1)*sc + (-18)*az ≤ (-21:ℤ) := by
    clear * - cg145raw
    omega
  have cg146raw : 5*((2)*a + (-1)*h + (-14)*o + (-13)*g + (-24)*g1 + (5)*zd + (-12)*wp + (2)*m + (1)*yy + (11)*zz + (2)*e2 + (-7)*th + (-3)*k + (-6)*kr + (12)*loss + (23)*R + (2)*fw + (88)*x + (14)*Vv + (2)*ep + (-19)*az) ≤ (-114:ℤ) := by linarith only [u20, u9, cg144, u17, u11, u8, cg145, u14, u15, u12, u13, u18, u19, u2, u23, u10, u21, cg72, u4, u16, u6]
  have cg146 : (2)*a + (-1)*h + (-14)*o + (-13)*g + (-24)*g1 + (5)*zd + (-12)*wp + (2)*m + (1)*yy + (11)*zz + (2)*e2 + (-7)*th + (-3)*k + (-6)*kr + (12)*loss + (23)*R + (2)*fw + (88)*x + (14)*Vv + (2)*ep + (-19)*az ≤ (-23:ℤ) := by
    clear * - cg146raw
    omega
  have cg147raw : 101*((1)*a + (-2)*h + (-16)*o + (-17)*g + (-27)*g1 + (7)*zd + (-12)*wp + (3)*m + (2)*yy + (11)*zz + (4)*e2 + (-7)*th + (-3)*k + (-10)*kr + (13)*loss + (25)*R + (1)*fw + (101)*x + (18)*Vv + (3)*ep + (-25)*az) ≤ (-2789:ℤ) := by linarith only [cg72, u9, u18, u6, u8, u12, u4, cg144, u19, u10, u20, u11, u16, u14, u23, u21, u17, u2, u13, cg142, cg107]
  have cg147 : (1)*a + (-2)*h + (-16)*o + (-17)*g + (-27)*g1 + (7)*zd + (-12)*wp + (3)*m + (2)*yy + (11)*zz + (4)*e2 + (-7)*th + (-3)*k + (-10)*kr + (13)*loss + (25)*R + (1)*fw + (101)*x + (18)*Vv + (3)*ep + (-25)*az ≤ (-28:ℤ) := by
    clear * - cg147raw
    omega
  have cg148raw : 10*((1)*a + (-3)*h + (-13)*o + (-16)*g + (-52)*g1 + (7)*zd + (-15)*wp + (2)*m + (3)*yy + (25)*zz + (-1)*e2 + (-10)*th + (-1)*k + (-10)*kr + (20)*loss + (51)*R + (159)*x + (20)*Vv + (1)*ep + (-25)*az) ≤ (-317:ℤ) := by linarith only [u6, u23, u10, cg117, u9, u20, u19, u11, u12, u8, u18, u13, cg72, u17, u14, u1, u15, cg146, cg145, u21, u4, u2]
  have cg148 : (1)*a + (-3)*h + (-13)*o + (-16)*g + (-52)*g1 + (7)*zd + (-15)*wp + (2)*m + (3)*yy + (25)*zz + (-1)*e2 + (-10)*th + (-1)*k + (-10)*kr + (20)*loss + (51)*R + (159)*x + (20)*Vv + (1)*ep + (-25)*az ≤ (-32:ℤ) := by
    clear * - cg148raw
    omega
  have cg149raw : 13*((2)*a + (-4)*h + (-22)*o + (-26)*g + (-63)*g1 + (11)*zd + (-25)*wp + (3)*m + (4)*yy + (30)*zz + (-15)*th + (-4)*k + (-16)*kr + (29)*loss + (61)*R + (4)*fw + (213)*x + (30)*Vv + (1)*sc + (3)*ep + (-39)*az) ≤ (-628:ℤ) := by linarith only [u19, u14, u9, u20, u23, u18, u6, cg147, u10, u13, u8, cg146, u15, u17, u12, u2, cg148, u4, u11, u16]
  have cg149 : (2)*a + (-4)*h + (-22)*o + (-26)*g + (-63)*g1 + (11)*zd + (-25)*wp + (3)*m + (4)*yy + (30)*zz + (-15)*th + (-4)*k + (-16)*kr + (29)*loss + (61)*R + (4)*fw + (213)*x + (30)*Vv + (1)*sc + (3)*ep + (-39)*az ≤ (-49:ℤ) := by
    clear * - cg149raw
    omega
  have cg152raw : 2*((-1)*h + (-9)*o + (-9)*g + (-14)*g1 + (4)*zd + (-6)*wp + (1)*m + (1)*yy + (5)*zz + (3)*e2 + (-4)*th + (-2)*k + (-6)*kr + (7)*loss + (12)*R + (55)*x + (12)*Vv + (-1)*sc + (3)*ep + (-16)*az) ≤ (-29:ℤ) := by linarith only [cg37, cg147, u17, u21, u16, u6, u15, u10, u4, u18, u19, u5]
  have cg152 : (-1)*h + (-9)*o + (-9)*g + (-14)*g1 + (4)*zd + (-6)*wp + (1)*m + (1)*yy + (5)*zz + (3)*e2 + (-4)*th + (-2)*k + (-6)*kr + (7)*loss + (12)*R + (55)*x + (12)*Vv + (-1)*sc + (3)*ep + (-16)*az ≤ (-15:ℤ) := by
    clear * - cg152raw
    omega
  have cg153raw : 20*((-3)*h + (-23)*o + (-23)*g + (-39)*g1 + (10)*zd + (-18)*wp + (1)*m + (3)*yy + (17)*zz + (6)*e2 + (-9)*th + (-4)*k + (-16)*kr + (19)*loss + (35)*R + (-1)*fw + (147)*x + (26)*Vv + (5)*ep + (-34)*az) ≤ (-789:ℤ) := by linarith only [u20, u23, u21, u14, u9, u6, cg147, u2, u13, u17, u11, u18, u8, cg149, u10, u16, u19, u15, u4, u12, cg152]
  have cg153 : (-3)*h + (-23)*o + (-23)*g + (-39)*g1 + (10)*zd + (-18)*wp + (1)*m + (3)*yy + (17)*zz + (6)*e2 + (-9)*th + (-4)*k + (-16)*kr + (19)*loss + (35)*R + (-1)*fw + (147)*x + (26)*Vv + (5)*ep + (-34)*az ≤ (-40:ℤ) := by
    clear * - cg153raw
    omega
  have cg154raw : 4*((-2)*h + (-15)*o + (-15)*g + (-29)*g1 + (6)*zd + (-12)*wp + (1)*m + (2)*yy + (14)*zz + (4)*e2 + (-7)*th + (-3)*k + (-11)*kr + (14)*loss + (26)*R + (105)*x + (17)*Vv + (1)*sc + (3)*ep + (-22)*az) ≤ (-107:ℤ) := by linarith only [u14, u6, cg147, u2, u13, u17, u11, u18, u8, cg149, u10, u16, u19, u15, u4, u12, cg152]
  have cg154 : (-2)*h + (-15)*o + (-15)*g + (-29)*g1 + (6)*zd + (-12)*wp + (1)*m + (2)*yy + (14)*zz + (4)*e2 + (-7)*th + (-3)*k + (-11)*kr + (14)*loss + (26)*R + (105)*x + (17)*Vv + (1)*sc + (3)*ep + (-22)*az ≤ (-27:ℤ) := by
    clear * - cg154raw
    omega
  have cg155raw : 13*((-3)*h + (-20)*o + (-19)*g + (-38)*g1 + (10)*zd + (-18)*wp + (3)*m + (3)*yy + (17)*zz + (6)*e2 + (-11)*th + (-5)*k + (-12)*kr + (18)*loss + (35)*R + (143)*x + (25)*Vv + (4)*ep + (-33)*az) ≤ (-486:ℤ) := by linarith only [u18, u19, u17, u23, u8, u13, u20, cg153, u16, cg154, cg72, cg152, u11, u4, u6, u9, u14, u10, cg142]
  have cg155 : (-3)*h + (-20)*o + (-19)*g + (-38)*g1 + (10)*zd + (-18)*wp + (3)*m + (3)*yy + (17)*zz + (6)*e2 + (-11)*th + (-5)*k + (-12)*kr + (18)*loss + (35)*R + (143)*x + (25)*Vv + (4)*ep + (-33)*az ≤ (-38:ℤ) := by
    clear * - cg155raw
    omega
  have cg157raw : 47*((1)*a + (-3)*h + (-21)*o + (-23)*g + (-45)*g1 + (11)*zd + (-21)*wp + (4)*m + (3)*yy + (19)*zz + (1)*e2 + (-12)*th + (-3)*k + (-14)*kr + (21)*loss + (43)*R + (1)*fw + (163)*x + (27)*Vv + (-1)*sc + (2)*ep + (-36)*az) ≤ (-1910:ℤ) := by linarith only [u10, u13, u8, u9, u4, u23, u19, u21, u14, u12, u16, cg155, cg145, u2, u11, u20, u6, u15, u18, u17, cg149]
  have cg157 : (1)*a + (-3)*h + (-21)*o + (-23)*g + (-45)*g1 + (11)*zd + (-21)*wp + (4)*m + (3)*yy + (19)*zz + (1)*e2 + (-12)*th + (-3)*k + (-14)*kr + (21)*loss + (43)*R + (1)*fw + (163)*x + (27)*Vv + (-1)*sc + (2)*ep + (-36)*az ≤ (-41:ℤ) := by
    clear * - cg157raw
    omega
  have cg158raw : 92*((2)*a + (-6)*h + (-35)*o + (-36)*g + (-82)*g1 + (17)*zd + (-36)*wp + (6)*m + (6)*yy + (38)*zz + (8)*e2 + (-24)*th + (-7)*k + (-24)*kr + (39)*loss + (79)*R + (4)*fw + (291)*x + (46)*Vv + (6)*ep + (-60)*az) ≤ (-6751:ℤ) := by linarith only [u13, u8, u10, u4, u9, u20, u23, u11, u21, u6, u2, u18, u17, u12, u14, cg157, u16, u15, u19, cg155, cg149]
  have cg158 : (2)*a + (-6)*h + (-35)*o + (-36)*g + (-82)*g1 + (17)*zd + (-36)*wp + (6)*m + (6)*yy + (38)*zz + (8)*e2 + (-24)*th + (-7)*k + (-24)*kr + (39)*loss + (79)*R + (4)*fw + (291)*x + (46)*Vv + (6)*ep + (-60)*az ≤ (-74:ℤ) := by
    clear * - cg158raw
    omega
  have cg159raw : 46*((1)*a + (-5)*h + (-30)*o + (-31)*g + (-82)*g1 + (15)*zd + (-31)*wp + (4)*m + (5)*yy + (39)*zz + (6)*e2 + (-20)*th + (-3)*k + (-22)*kr + (35)*loss + (78)*R + (2)*fw + (275)*x + (41)*Vv + (-1)*sc + (5)*ep + (-53)*az) ≤ (-2901:ℤ) := by linarith only [u9, u6, u4, u14, u8, u17, u10, u11, u1, u19, u18, u12, cg117, u20, cg155, u21, u13, u16, u23, u2, u15, cg158]
  have cg159 : (1)*a + (-5)*h + (-30)*o + (-31)*g + (-82)*g1 + (15)*zd + (-31)*wp + (4)*m + (5)*yy + (39)*zz + (6)*e2 + (-20)*th + (-3)*k + (-22)*kr + (35)*loss + (78)*R + (2)*fw + (275)*x + (41)*Vv + (-1)*sc + (5)*ep + (-53)*az ≤ (-64:ℤ) := by
    clear * - cg159raw
    omega
  have cg161raw : 64*((1)*a + (-6)*h + (-31)*o + (-32)*g + (-80)*g1 + (18)*zd + (-32)*wp + (5)*m + (6)*yy + (35)*zz + (9)*e2 + (-22)*th + (-5)*k + (-25)*kr + (36)*loss + (77)*R + (2)*fw + (284)*x + (49)*Vv + (-2)*sc + (6)*ep + (-62)*az) ≤ (-4367:ℤ) := by linarith only [u16, u9, u12, u18, u21, u10, cg37, u15, u6, cg157, u23, u17, u19, u14, cg155, cg159, u20, u4, u8, u11]
  have cg161 : (1)*a + (-6)*h + (-31)*o + (-32)*g + (-80)*g1 + (18)*zd + (-32)*wp + (5)*m + (6)*yy + (35)*zz + (9)*e2 + (-22)*th + (-5)*k + (-25)*kr + (36)*loss + (77)*R + (2)*fw + (284)*x + (49)*Vv + (-2)*sc + (6)*ep + (-62)*az ≤ (-69:ℤ) := by
    clear * - cg161raw
    omega
  have cg164raw : 2*((-2)*h + (-10)*o + (-12)*g + (-23)*g1 + (5)*zd + (-10)*wp + (1)*m + (2)*yy + (10)*zz + (1)*e2 + (-5)*th + (-2)*k + (-6)*kr + (11)*loss + (22)*R + (79)*x + (12)*Vv + (1)*ep + (-16)*az) ≤ (-41:ℤ) := by linarith only [u13, u9, u20, u15, u6, cg157, u4, u21, u10, u11]
  have cg164 : (-2)*h + (-10)*o + (-12)*g + (-23)*g1 + (5)*zd + (-10)*wp + (1)*m + (2)*yy + (10)*zz + (1)*e2 + (-5)*th + (-2)*k + (-6)*kr + (11)*loss + (22)*R + (79)*x + (12)*Vv + (1)*ep + (-16)*az ≤ (-21:ℤ) := by
    clear * - cg164raw
    omega
  have cg166raw : 45*((-7)*h + (-35)*o + (-37)*g + (-90)*g1 + (22)*zd + (-37)*wp + (4)*m + (7)*yy + (39)*zz + (10)*e2 + (-25)*th + (-8)*k + (-27)*kr + (43)*loss + (85)*R + (3)*fw + (326)*x + (58)*Vv + (-2)*sc + (7)*ep + (-74)*az) ≤ (-3569:ℤ) := by linarith only [u9, u2, u18, u4, u20, u13, cg161, u8, u17, u11, u6, u21, u16, u15, u23, u12, u19, cg37, u10, cg164, u14]
  have cg166 : (-7)*h + (-35)*o + (-37)*g + (-90)*g1 + (22)*zd + (-37)*wp + (4)*m + (7)*yy + (39)*zz + (10)*e2 + (-25)*th + (-8)*k + (-27)*kr + (43)*loss + (85)*R + (3)*fw + (326)*x + (58)*Vv + (-2)*sc + (7)*ep + (-74)*az ≤ (-80:ℤ) := by
    clear * - cg166raw
    omega
  have cg167raw : 38*((1)*a + (-1)*h + (-10)*o + (-10)*g + (-28)*g1 + (4)*zd + (-8)*wp + (2)*m + (1)*yy + (13)*zz + (-8)*th + (-2)*k + (-4)*kr + (11)*loss + (27)*R + (-2)*fw + (82)*x + (9)*Vv + (1)*sc + (1)*ep + (-13)*az) ≤ (-749:ℤ) := by linarith only [u15, u10, u16, u14, u12, cg166, u20, u6, u18, u23, u4, cg164, u8, u11, u21, cg72, u2, u19, u9, u17, u13]
  have cg167 : (1)*a + (-1)*h + (-10)*o + (-10)*g + (-28)*g1 + (4)*zd + (-8)*wp + (2)*m + (1)*yy + (13)*zz + (-8)*th + (-2)*k + (-4)*kr + (11)*loss + (27)*R + (-2)*fw + (82)*x + (9)*Vv + (1)*sc + (1)*ep + (-13)*az ≤ (-20:ℤ) := by
    clear * - cg167raw
    omega
  have cg169raw : 3*((-4)*h + (-16)*o + (-18)*g + (-48)*g1 + (11)*zd + (-19)*wp + (3)*m + (4)*yy + (20)*zz + (3)*e2 + (-15)*th + (-4)*k + (-13)*kr + (22)*loss + (46)*R + (167)*x + (29)*Vv + (-1)*sc + (3)*ep + (-37)*az) ≤ (-121:ℤ) := by linarith only [u12, u6, u21, cg164, u19, u8, u9, u11, u10, u2, u16, u14, u15, cg166, cg167, u20, u4]
  have cg169 : (-4)*h + (-16)*o + (-18)*g + (-48)*g1 + (11)*zd + (-19)*wp + (3)*m + (4)*yy + (20)*zz + (3)*e2 + (-15)*th + (-4)*k + (-13)*kr + (22)*loss + (46)*R + (167)*x + (29)*Vv + (-1)*sc + (3)*ep + (-37)*az ≤ (-41:ℤ) := by
    clear * - cg169raw
    omega
  have cg171raw : 7*((1)*a + (-1)*h + (-8)*o + (-8)*g + (-17)*g1 + (4)*zd + (-6)*wp + (2)*m + (1)*yy + (7)*zz + (3)*e2 + (-6)*th + (-6)*kr + (7)*loss + (17)*R + (-1)*fw + (55)*x + (10)*Vv + (-1)*sc + (1)*ep + (-13)*az) ≤ (-96:ℤ) := by linarith only [u23, u13, u9, u17, cg169, u4, u10, u18, u20, u6, u12, u19, u16, u21, u14, u8, u11, u15, cg37, u2, u0]
  have cg171 : (1)*a + (-1)*h + (-8)*o + (-8)*g + (-17)*g1 + (4)*zd + (-6)*wp + (2)*m + (1)*yy + (7)*zz + (3)*e2 + (-6)*th + (-6)*kr + (7)*loss + (17)*R + (-1)*fw + (55)*x + (10)*Vv + (-1)*sc + (1)*ep + (-13)*az ≤ (-14:ℤ) := by
    clear * - cg171raw
    omega
  have cg172raw : 7*((1)*g + (1)*g1 + (1)*zd + (1)*m + (-1)*zz + (-1)*th + (-2)*k + (-1)*kr + (-1)*R + (-1)*fw + (3)*x + (2)*Vv + (1)*sc + (-1)*ep + (-1)*az) ≤ (-6:ℤ) := by linarith only [u23, u6, u10, u18, cg37, u8, u13, u20, u14, u21, u15, u17, u11, u0]
  have cg172 : (1)*g + (1)*g1 + (1)*zd + (1)*m + (-1)*zz + (-1)*th + (-2)*k + (-1)*kr + (-1)*R + (-1)*fw + (3)*x + (2)*Vv + (1)*sc + (-1)*ep + (-1)*az ≤ (-1:ℤ) := by
    clear * - cg172raw
    omega
  have cg173raw : 10*((-1)*h + (-3)*o + (-4)*g + (-11)*g1 + (4)*zd + (-3)*wp + (1)*m + (1)*yy + (4)*zz + (2)*e2 + (-3)*th + (-1)*k + (-6)*kr + (6)*loss + (11)*R + (43)*x + (10)*Vv + (-2)*ep + (-11)*az) ≤ (-87:ℤ) := by linarith only [u10, u8, u18, u9, cg72, u17, u6, cg172, u0, u23, u21, u13, cg171, u15, u20, u14, u11]
  have cg173 : (-1)*h + (-3)*o + (-4)*g + (-11)*g1 + (4)*zd + (-3)*wp + (1)*m + (1)*yy + (4)*zz + (2)*e2 + (-3)*th + (-1)*k + (-6)*kr + (6)*loss + (11)*R + (43)*x + (10)*Vv + (-2)*ep + (-11)*az ≤ (-9:ℤ) := by
    clear * - cg173raw
    omega
  have cg174raw : 3*((2)*a + (-1)*h + (-9)*o + (-8)*g + (-41)*g1 + (7)*zd + (-7)*wp + (3)*m + (1)*yy + (20)*zz + (3)*e2 + (-8)*th + (3)*k + (-10)*kr + (14)*loss + (43)*R + (-2)*fw + (118)*x + (17)*Vv + (-2)*sc + (-3)*ep + (-21)*az) ≤ (-56:ℤ) := by linarith only [u17, u12, u14, u23, u9, u13, u6, u21, u11, u18, cg117, cg171, u2, u1, u10, cg72, cg173, u19, u8, u4, u0]
  have cg174 : (2)*a + (-1)*h + (-9)*o + (-8)*g + (-41)*g1 + (7)*zd + (-7)*wp + (3)*m + (1)*yy + (20)*zz + (3)*e2 + (-8)*th + (3)*k + (-10)*kr + (14)*loss + (43)*R + (-2)*fw + (118)*x + (17)*Vv + (-2)*sc + (-3)*ep + (-21)*az ≤ (-19:ℤ) := by
    clear * - cg174raw
    omega
  have cg175raw : 13*((2)*a + (-2)*h + (-15)*o + (-16)*g + (-43)*g1 + (10)*zd + (-11)*wp + (4)*m + (2)*yy + (17)*zz + (5)*e2 + (-12)*th + (1)*k + (-16)*kr + (17)*loss + (43)*R + (-3)*fw + (139)*x + (26)*Vv + (-2)*sc + (-2)*ep + (-32)*az) ≤ (-379:ℤ) := by linarith only [u11, cg173, u21, u4, cg174, u23, u6, u14, u17, u9, u8, u20, u15, u13, cg171, u12, u10, u18, u2, u16]
  have cg175 : (2)*a + (-2)*h + (-15)*o + (-16)*g + (-43)*g1 + (10)*zd + (-11)*wp + (4)*m + (2)*yy + (17)*zz + (5)*e2 + (-12)*th + (1)*k + (-16)*kr + (17)*loss + (43)*R + (-3)*fw + (139)*x + (26)*Vv + (-2)*sc + (-2)*ep + (-32)*az ≤ (-30:ℤ) := by
    clear * - cg175raw
    omega
  linarith only [cg117, cg171, cg175, u1, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u2, u20, u21, u23, u4, u5, u6, u8, u9]

private theorem transportLeaf22 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : ep ≤ th - m) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : o = 2 * e2 + zz) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf23 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 0 ≤ chg) (u3 : 0 ≤ zd) (u4 : 16 * az ≤ 5 * H) (u5 : 16 ≤ H) (u6 : 2 * ep ≤ k) (u7 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : Vv = kr - 2 * x) (u10 : fw = wp + (R - g1)) (u11 : g1 = H) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g + zd) (u20 : x = e2 + wp) (u21 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf24 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc pb chg H az : ℤ} (u0 : 0 ≤ a) (u1 : 0 ≤ chg) (u2 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u3 : 6 * H ≤ 16 * az) (u4 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : P = e2 + 2 * wp) (u6 : Vv = kr - 2 * x) (u7 : fw = wp + (R - g1)) (u8 : g - R - pb ≤ P) (u9 : g1 = H) (u10 : k = 2 * kr) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : zd = 0) (u21 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf25 {h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ zd) (u4 : 2 * pb - (th - ep - h) = 0) (u5 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u6 : 6 * H ≤ 16 * az) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : Vv = kr - 2 * x) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = H) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : m ≤ 2 * th) (u17 : o = 2 * e2 + zz) (u18 : sc = k + R - g1) (u19 : th = o + 2 * g) (u20 : wp = g + zd) (u21 : x = e2 + wp) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf26 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 0 ≤ chg) (u3 : 0 ≤ h) (u4 : 2 * pb - (th - ep - h) = 1) (u5 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u6 : 6 * H ≤ 16 * az) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : Vv = kr - 2 * x) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = H) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th - m - a = 2 * R) (u19 : th = o + 2 * g) (u20 : wp = g + zd) (u21 : x = e2 + wp) (u22 : zd = 0) (u23 : zz = 0) : False := by
  omega

private theorem transportLeaf27 {o g1 yd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : fw = wp + (R - g1)) (u9 : g1 = H) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf28 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf29 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf30 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 0) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf31 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf32 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : ep ≤ th - m) (u8 : fw = wp + (R - g1)) (u9 : g + zd ≤ wp) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : o = 2 * e2 + zz) (u13 : th = o + 2 * g) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf33 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 0 ≤ zd) (u6 : 16 ≤ H) (u7 : 2 * ep ≤ k) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf34 {o g g1 zd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 16 ≤ H) (u6 : 2 * H ≤ g1) (u7 : 2 * ep ≤ k) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf35 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf36 {o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 2 * H ≤ g1) (u3 : 2 * ep ≤ k) (u4 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : P = e2 + 2 * wp) (u6 : fw = wp + (R - g1)) (u7 : g - R - pb ≤ P) (u8 : g1 - H ≤ chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : pb = 0) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf37 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ zd) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf38 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ zd) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 1) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf39 {o g1 yd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : fw = wp + (R - g1)) (u9 : g1 - H ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf40 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf41 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf42 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 0) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf43 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf44 {o g1 P wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf45 {a h o g1 P wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf46 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 16 ≤ H) (u6 : 2 * H ≤ g1) (u7 : 2 * ep ≤ k) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf47 {a o g g1 zd wp zz e2 k loss R fw x sc chg : ℤ} (u0 : 0 ≤ a + zz + 4 * sc) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : a = 0) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 0) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : wp = g + zd) (u13 : x = e2 + wp) (u14 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf48 {a o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 2 * ep ≤ k) (u4 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : a = 0) (u6 : fw = wp + (R - g1)) (u7 : g1 = 0) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : th - m - a = 2 * R) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf49 {o g1 yd wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g1) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ yd) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : o = 2 * e2 + zz) (u12 : wp = g1 + yd) (u13 : x = e2 + wp) (u14 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf50 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g1) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 0 ≤ yd) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf51 {a o g g1 yd P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g1) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : a = 0) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : wp = g1 + yd) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf52 {h o g g1 yd P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g1) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 0 ≤ yd) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 0) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : wp = g1 + yd) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf53 {a h o g g1 yd P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g1) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 0 ≤ yd) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a = 0) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf54 {a h o g1 P wp yy zz e2 k loss R fw x sc chg : ℤ} (u0 : 0 ≤ P) (u1 : 0 ≤ a + zz + 4 * sc) (u2 : 0 ≤ chg) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : x = e2 + wp) (u14 : yy ≤ 1) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf55 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 2 * ep ≤ k) (u4 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : ep ≤ th - m) (u6 : fw = wp + (R - g1)) (u7 : g + zd ≤ wp) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : th = o + 2 * g) (u13 : x = e2 + wp) (u14 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf56 {a o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 2 * ep ≤ k) (u4 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : a = 0) (u6 : fw = wp + (R - g1)) (u7 : g + zd ≤ wp) (u8 : g1 = 0) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf57 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 16 * az ≤ 5 * H) (u4 : 16 ≤ H) (u5 : 2 * ep ≤ k) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : Vv = kr - 2 * x) (u9 : a = 0) (u10 : fw = wp + (R - g1)) (u11 : g1 = H) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g + zd) (u20 : x = e2 + wp) (u21 : zz = 1) : False := by
  omega

private theorem transportLeaf58 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc pb chg H az : ℤ} (u0 : 0 ≤ chg) (u1 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u2 : 6 * H ≤ 16 * az) (u3 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u4 : P = e2 + 2 * wp) (u5 : Vv = kr - 2 * x) (u6 : a = 0) (u7 : fw = wp + (R - g1)) (u8 : g - R - pb ≤ P) (u9 : g1 = H) (u10 : k = 2 * kr) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : zd = 0) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf59 {a h o g g1 zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yy) (u4 : 2 * pb - (th - ep - h) = 0) (u5 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u6 : 6 * H ≤ 16 * az) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : Vv = kr - 2 * x) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : g1 = H) (u15 : k = 2 * kr) (u16 : loss = -(o + 2 * fw)) (u17 : loss ≤ 2 * m - th) (u18 : o = 2 * e2 + zz) (u19 : sc = k + R - g1) (u20 : th - m - a = 2 * R) (u21 : th = o + 2 * g) (u22 : wp = g + zd) (u23 : x = e2 + wp) (u24 : zd = 0) (u25 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25]

private theorem transportLeaf60 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 16 * az ≤ 5 * H) (u6 : 2 * ep ≤ k) (u7 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : Vv = kr - 2 * x) (u10 : a = 0) (u11 : fw = wp + (R - g1)) (u12 : g1 = H) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th - m - a = 2 * R) (u19 : th = o + 2 * g) (u20 : wp = g + zd) (u21 : x = e2 + wp) (u22 : zz = 1) : False := by
  omega

private theorem transportLeaf61 {a h o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ th - ep - h) (u4 : 0 ≤ zd) (u5 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u6 : 6 * H ≤ 16 * az) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : Vv = kr - 2 * x) (u9 : a = 0) (u10 : fw = wp + (R - g1)) (u11 : g1 = H) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g + zd) (u20 : x = e2 + wp) (u21 : zz = 1) : False := by
  omega

private theorem transportLeaf62 {o g1 yd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : fw = wp + (R - g1)) (u8 : g1 - H ≤ chg) (u9 : g1 = H) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf63 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 - H ≤ chg) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf64 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 - H ≤ chg) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf65 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf66 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf67 {o g g1 yd zd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : fw = wp + (R - g1)) (u8 : g + zd = g1 + yd) (u9 : g + zd ≤ wp) (u10 : g1 - H ≤ chg) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 0) (u14 : o = 2 * e2 + zz) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf68 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 16 ≤ H) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf69 {a o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 16 ≤ H) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : a = 0) (u8 : fw = wp + (R - g1)) (u9 : g + zd = g1 + yd) (u10 : g + zd ≤ wp) (u11 : g1 - H ≤ chg) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf70 {o g1 P wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf71 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 - H ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf72 {a o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 2 * H ≤ g1) (u3 : 2 * ep ≤ k) (u4 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : a = 0) (u6 : fw = wp + (R - g1)) (u7 : g1 - H ≤ chg) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : th - m - a = 2 * R) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  omega

private theorem transportLeaf73 {o g1 yd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : fw = wp + (R - g1)) (u9 : g1 - H ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf74 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf75 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf76 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 0) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf77 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf78 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 - H ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf79 {a o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : a = 0) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf80 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g1) (u3 : 0 ≤ h) (u4 : 0 ≤ yd) (u5 : 1 ≤ a) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf81 {a o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ o) (u4 : 1 ≤ a) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf82 {a h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 1 ≤ a) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf83 {a h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 1 ≤ a) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 1) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf84 {a h o g1 P wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ h) (u4 : 1 ≤ a) (u5 : 2 * ep ≤ k) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf85 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g1) (u3 : 0 ≤ h) (u4 : 0 ≤ m) (u5 : 0 ≤ yd) (u6 : 0 ≤ zd) (u7 : 2 * ep ≤ k) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  omega

private theorem transportLeaf86 {a h o g1 P wp m yy zz e2 k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ h) (u4 : 0 ≤ m) (u5 : 1 ≤ a) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : x = e2 + wp) (u15 : yy ≤ 1) (u16 : zz = 1) : False := by
  omega

private theorem transportLeaf87 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 1 ≤ a) (u4 : 16 * az ≤ 5 * H) (u5 : 16 ≤ H) (u6 : 2 * ep ≤ k) (u7 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : Vv = kr - 2 * x) (u10 : fw = wp + (R - g1)) (u11 : g1 = H) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g + zd) (u20 : x = e2 + wp) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf88 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc pb chg H az : ℤ} (u0 : 0 ≤ chg) (u1 : 1 ≤ a) (u2 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u3 : 6 * H ≤ 16 * az) (u4 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : P = e2 + 2 * wp) (u6 : Vv = kr - 2 * x) (u7 : fw = wp + (R - g1)) (u8 : g - R - pb ≤ P) (u9 : g1 = H) (u10 : k = 2 * kr) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : zd = 0) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf89 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 1 ≤ a) (u4 : 2 * pb - (th - ep - h) = 0) (u5 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u6 : 6 * H ≤ 16 * az) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : Vv = kr - 2 * x) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = H) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th - m - a = 2 * R) (u19 : th = o + 2 * g) (u20 : wp = g + zd) (u21 : x = e2 + wp) (u22 : zd = 0) (u23 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23]

private theorem transportLeaf90 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 1 ≤ a) (u4 : 2 * pb - (th - ep - h) = 1) (u5 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u6 : 6 * H ≤ 16 * az) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : Vv = kr - 2 * x) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = H) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th - m - a = 2 * R) (u19 : th = o + 2 * g) (u20 : wp = g + zd) (u21 : x = e2 + wp) (u22 : zd = 0) (u23 : zz = 1) : False := by
  omega

private theorem transportLeaf91 {a h o g1 yd wp m yy zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ m) (u4 : 0 ≤ yd) (u5 : 1 ≤ a) (u6 : 16 ≤ H) (u7 : 2 * ep ≤ k) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 0) (u14 : o = 2 * e2 + zz) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf92 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf93 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf94 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 0) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf95 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf96 {o g g1 yd zd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 2 * ep ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : fw = wp + (R - g1)) (u9 : g + zd = g1 + yd) (u10 : g + zd ≤ wp) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 0) (u14 : o = 2 * e2 + zz) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf97 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 0 ≤ zd) (u6 : 16 ≤ H) (u7 : 2 * ep ≤ k) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf98 {o g g1 zd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 16 ≤ H) (u6 : 2 * H ≤ g1) (u7 : 2 * ep ≤ k) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf99 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 0 ≤ zd) (u4 : 1 ≤ a) (u5 : 16 ≤ H) (u6 : 2 * H ≤ g1) (u7 : 2 * ep ≤ k) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : a + h = 2 * o + yy) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf100 {a o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 1 ≤ a) (u2 : 2 * H ≤ g1) (u3 : 2 * ep ≤ k) (u4 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : P = e2 + 2 * wp) (u6 : fw = wp + (R - g1)) (u7 : g - R - pb ≤ P) (u8 : g1 - H ≤ chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : o = 2 * e2 + zz) (u12 : pb = 0) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : zd = 0) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf101 {a h o g g1 P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 1 ≤ a) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf102 {a h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 1 ≤ a) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 1) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zd = 0) (u19 : zz = 1) : False := by
  have cg31raw : 3*((-1)*a + (-1)*h + (2)*o + (2)*g + (-1)*wp + (-1)*m + (-1)*zz + (-2)*e2 + (1)*th + (1)*loss + (-2)*R + (1)*fw + (-2)*ep + (-1)*pb) ≤ (-2:ℤ) := by linarith only [u16, u13, u19, u18, u9, u2, u0, u7, u15, u14, u5, u11, u1, u12]
  have cg31 : (-1)*a + (-1)*h + (2)*o + (2)*g + (-1)*wp + (-1)*m + (-1)*zz + (-2)*e2 + (1)*th + (1)*loss + (-2)*R + (1)*fw + (-2)*ep + (-1)*pb ≤ (-1:ℤ) := by
    clear * - cg31raw
    omega
  linarith only [cg31, u1, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u2, u3, u4, u5, u6, u7, u8, u9]

private theorem transportLeaf103 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 16 ≤ H) (u6 : 2 * H ≤ g1) (u7 : 2 * ep ≤ k) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf104 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R)) (u5 : a = 1) (u6 : fw = wp + (R - g1)) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 0) (u9 : m + 4 ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf105 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 2 * ep ≤ k) (u4 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R)) (u5 : ep ≤ th - m) (u6 : fw = wp + (R - g1)) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th) (u9 : m + 4 ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : th = o + 2 * g) (u12 : wp = g + zd) (u13 : x = e2 + wp) (u14 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf106 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R)) (u5 : a = 1) (u6 : fw = wp + (R - g1)) (u7 : g1 = 0) (u8 : loss = -(o + 2 * fw)) (u9 : m + 4 ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th - m - a = 2 * R) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf107 {a h o g1 yd wp yy zz e2 k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ g1) (u2 : 0 ≤ yd) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 2 ≤ h) (u5 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R)) (u6 : a + h = 2 * o + yy) (u7 : a = 1) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : yy ≤ 1) (u16 : zz = 0) : False := by
  omega

private theorem transportLeaf108 {a h o g1 yd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ m) (u3 : 0 ≤ yd) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 2 ≤ h) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : a = 1) (u9 : ep ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  omega

private theorem transportLeaf109 {a o g g1 P wp m zz e2 th k loss R fw x sc pb chg : ℤ} (u0 : 0 ≤ chg) (u1 : 18 ≤ a + zz + 4 * sc) (u2 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R)) (u3 : P = e2 + 2 * wp) (u4 : a = 1) (u5 : fw = wp + (R - g1)) (u6 : g - R - pb ≤ P) (u7 : g1 = 0) (u8 : loss = -(o + 2 * fw)) (u9 : m + 4 ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : pb = 0) (u12 : sc = k + R - g1) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : th ≤ 2 * m) (u16 : x = e2 + wp) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf110 {a h o g g1 P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 18 ≤ a + zz + 4 * sc) (u3 : 2 * pb - (th - ep - h) = 0) (u4 : 2 ≤ h) (u5 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R)) (u6 : P = e2 + 2 * wp) (u7 : a = 1) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : m + 4 ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : th ≤ 2 * m) (u18 : x = e2 + wp) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf111 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ yd) (u3 : 2 * ep ≤ k) (u4 : 2 * pb - (th - ep - h) = 1) (u5 : 2 ≤ h) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : a = 1) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : m + 4 ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 0) : False := by
  omega

private theorem transportLeaf112 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ g) (u2 : 0 ≤ m) (u3 : 0 ≤ zd) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 2 ≤ h) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g + zd ≤ wp) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : m + 4 ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf113 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ wp) (u3 : 0 ≤ zd) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 2 ≤ h) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : m + 4 ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : th ≤ 2 * m) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf114 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ wp) (u2 : 0 ≤ zd) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 2 ≤ h) (u5 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R)) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g + zd ≤ wp) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : m + 4 ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : th ≤ 2 * m) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf115 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R)) (u5 : a = 1) (u6 : fw = wp + (R - g1)) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 0) (u9 : m + 4 ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  omega

private theorem transportLeaf116 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ zd) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 2 ≤ h) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : m + 4 ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf117 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H az : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ zd) (u2 : 16 * az ≤ 5 * H) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u5 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R)) (u6 : Vv = kr - 2 * x) (u7 : a = 1) (u8 : fw = wp + (R - g1)) (u9 : g1 = H) (u10 : k = 2 * kr) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : m + 4 ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : zz = 1) : False := by
  have cg35raw : 2*((-1)*a + (-1)*o + (-2)*g + (-2)*zz + (-1)*e2 + (-1)*k + (2)*kr + (-1)*fw + (-3)*sc + (-1)*az) ≤ (-35:ℤ) := by linarith only [u18, u15, u17, u4, u3, u8, u10, u12, u7, u6, u20, u11, u1, u19, u13, u14]
  have cg35 : (-1)*a + (-1)*o + (-2)*g + (-2)*zz + (-1)*e2 + (-1)*k + (2)*kr + (-1)*fw + (-3)*sc + (-1)*az ≤ (-18:ℤ) := by
    clear * - cg35raw
    omega
  have cg36raw : 65*((-1)*a + (1)*o + (-1)*g + (-4)*g1 + (-1)*zd + (-2)*m + (1)*zz + (-2)*e2 + (1)*th + (2)*kr + (2)*loss + (2)*R + (1)*fw + (5)*x + (-2)*Vv + (-2)*sc + (-2)*H + (9)*az) ≤ (-436:ℤ) := by linarith only [u19, u4, u18, u6, u15, u5, u20, u10, u11, u16, u0, u17, u7, u9, cg35, u12, u14, u1, u8, u2]
  have cg36 : (-1)*a + (1)*o + (-1)*g + (-4)*g1 + (-1)*zd + (-2)*m + (1)*zz + (-2)*e2 + (1)*th + (2)*kr + (2)*loss + (2)*R + (1)*fw + (5)*x + (-2)*Vv + (-2)*sc + (-2)*H + (9)*az ≤ (-7:ℤ) := by
    clear * - cg36raw
    omega
  have cg37raw : 3*((1)*o + (-1)*g + (-3)*g1 + (-2)*zd + (-1)*m + (-1)*zz + (-3)*e2 + (1)*k + (1)*loss + (3)*R + (4)*x + (-1)*Vv + (-5)*sc + (-1)*H + (6)*az) ≤ (-55:ℤ) := by linarith only [u20, u11, u17, u15, u8, u10, u16, u18, u9, u7, u6, u1, u12, cg36, u14, u3]
  have cg37 : (1)*o + (-1)*g + (-3)*g1 + (-2)*zd + (-1)*m + (-1)*zz + (-3)*e2 + (1)*k + (1)*loss + (3)*R + (4)*x + (-1)*Vv + (-5)*sc + (-1)*H + (6)*az ≤ (-19:ℤ) := by
    clear * - cg37raw
    omega
  linarith only [cg37, u0, u1, u10, u11, u12, u14, u15, u16, u17, u18, u19, u2, u20, u3, u4, u5, u6, u7, u8, u9]

private theorem transportLeaf118 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H az : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ zd) (u2 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u3 : 6 * H ≤ 16 * az) (u4 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R)) (u5 : Vv = kr - 2 * x) (u6 : a = 1) (u7 : fw = wp + (R - g1)) (u8 : g1 = H) (u9 : k = 2 * kr) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : m + 4 ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf119 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H az : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 16 * az ≤ 5 * H) (u5 : 18 ≤ a + zz + 4 * sc) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R)) (u8 : Vv = kr - 2 * x) (u9 : a = 1) (u10 : fw = wp + (R - g1)) (u11 : g1 = H) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g + zd) (u20 : x = e2 + wp) (u21 : zz = 1) : False := by
  have cg36raw : 176*((-1)*a + (-23)*g1 + (1)*wp + (14)*zz + (1)*e2 + (3)*k + (-1)*kr + (5)*loss + (23)*R + (51)*x + (2)*Vv + (-4)*sc + (1)*chg + (-3)*az) ≤ (3313:ℤ) := by linarith only [u8, u12, u7, u19, u5, u9, u2, u13, u6, u21, u0, u16, u20, u1, u15, u10, u3]
  have cg36 : (-1)*a + (-23)*g1 + (1)*wp + (14)*zz + (1)*e2 + (3)*k + (-1)*kr + (5)*loss + (23)*R + (51)*x + (2)*Vv + (-4)*sc + (1)*chg + (-3)*az ≤ (18:ℤ) := by
    clear * - cg36raw
    omega
  have cg40raw : 2*((-1)*o + (1)*zz + (1)*e2) ≤ (1:ℤ) := by linarith only [u2, u21, u15]
  have cg40 : (-1)*o + (1)*zz + (1)*e2 ≤ (0:ℤ) := by
    clear * - cg40raw
    omega
  have cg41raw : 1065*((-1)*o + (-12)*g1 + (2)*wp + (-1)*m + (7)*zz + (2)*e2 + (3)*k + (-2)*kr + (2)*loss + (12)*R + (-2)*fw + (24)*x + (2)*Vv + (-5)*sc + (-4)*H + (11)*az) ≤ (1249:ℤ) := by linarith only [u8, u10, u13, u16, u0, u12, u19, u21, u6, u1, u20, cg40, u9, u15, u4, u17, u18, u11, u5, cg36, u14]
  have cg41 : (-1)*o + (-12)*g1 + (2)*wp + (-1)*m + (7)*zz + (2)*e2 + (3)*k + (-2)*kr + (2)*loss + (12)*R + (-2)*fw + (24)*x + (2)*Vv + (-5)*sc + (-4)*H + (11)*az ≤ (1:ℤ) := by
    clear * - cg41raw
    omega
  have cg42raw : 5*((2)*g + (-9)*g1 + (-1)*zd + (1)*wp + (-1)*m + (6)*zz + (1)*e2 + (-1)*th + (2)*k + (-2)*kr + (2)*loss + (11)*R + (-2)*fw + (18)*x + (-3)*sc + (-4)*H + (12)*az) ≤ (-1:ℤ) := by linarith only [u15, u8, cg41, u21, u19, u11, u18, u1, u17, u16, u14, u9, u12, u6, u3, u20, u10, cg40]
  have cg42 : (2)*g + (-9)*g1 + (-1)*zd + (1)*wp + (-1)*m + (6)*zz + (1)*e2 + (-1)*th + (2)*k + (-2)*kr + (2)*loss + (11)*R + (-2)*fw + (18)*x + (-3)*sc + (-4)*H + (12)*az ≤ (-1:ℤ) := by
    clear * - cg42raw
    omega
  have cg43raw : 16*((1)*a + (1)*o + (1)*g + (-3)*g1 + (-1)*wp + (1)*zz + (-2)*e2 + (-1)*th + (1)*loss + (5)*R + (13)*x + (3)*Vv + (-2)*sc + (-4)*H + (9)*az) ≤ (-1:ℤ) := by linarith only [u11, u17, u6, u8, u12, u19, cg42, u10, u16, u15, u20, u4, u21, u13, u9, u14, u5, u18, u3]
  have cg43 : (1)*a + (1)*o + (1)*g + (-3)*g1 + (-1)*wp + (1)*zz + (-2)*e2 + (-1)*th + (1)*loss + (5)*R + (13)*x + (3)*Vv + (-2)*sc + (-4)*H + (9)*az ≤ (-1:ℤ) := by
    clear * - cg43raw
    omega
  have cg44raw : 7*((-8)*g1 + (3)*zz + (1)*k + (1)*kr + (2)*loss + (10)*R + (18)*x + (1)*Vv + (-6)*sc + (-1)*H) ≤ (-76:ℤ) := by linarith only [u13, u18, u19, u5, u15, u14, u17, u16, u6, u3, u21, u12, u20, u8, u11, cg43, u10, u9, cg36, u0]
  have cg44 : (-8)*g1 + (3)*zz + (1)*k + (1)*kr + (2)*loss + (10)*R + (18)*x + (1)*Vv + (-6)*sc + (-1)*H ≤ (-11:ℤ) := by
    clear * - cg44raw
    omega
  have cg45raw : 157*((-1)*o + (-1)*g + (-8)*g1 + (-1)*zd + (1)*wp + (-1)*m + (4)*zz + (2)*kr + (2)*loss + (11)*R + (-2)*fw + (20)*x + (2)*Vv + (-4)*sc + (-1)*H + (-1)*az) ≤ (-550:ℤ) := by linarith only [u20, u13, u6, u21, u14, u10, cg44, u18, u12, u9, u17, u16, u15, u19, cg43, u0, u8, u11, u3, cg36]
  have cg45 : (-1)*o + (-1)*g + (-8)*g1 + (-1)*zd + (1)*wp + (-1)*m + (4)*zz + (2)*kr + (2)*loss + (11)*R + (-2)*fw + (20)*x + (2)*Vv + (-4)*sc + (-1)*H + (-1)*az ≤ (-4:ℤ) := by
    clear * - cg45raw
    omega
  linarith only [cg45, u0, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u3, u4, u5, u6, u7, u8, u9]

private theorem transportLeaf120 {h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 2 * pb - (th - ep - h) = 0) (u4 : 2 ≤ h) (u5 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u6 : 6 * H ≤ 16 * az) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : Vv = kr - 2 * x) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = H) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : m + 4 ≤ 2 * th) (u17 : o = 2 * e2 + zz) (u18 : sc = k + R - g1) (u19 : th = o + 2 * g) (u20 : wp = g + zd) (u21 : x = e2 + wp) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf121 {a h o g1 yd wp yy zz e2 k loss R fw x sc chg H : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 16 ≤ H) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 2 ≤ h) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g1 = H) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf122 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * ep ≤ k) (u6 : 2 ≤ h) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R)) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf123 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * ep ≤ k) (u6 : 2 ≤ h) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m + 4 ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf124 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : 2 ≤ h) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m + 4 ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf125 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 2 ≤ h) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m + 4 ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf126 {a h o g g1 yd zd wp yy zz e2 k loss R fw x sc chg H : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 16 ≤ H) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 2 ≤ h) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g + zd = g1 + yd) (u10 : g + zd ≤ wp) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 0) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf127 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ zd) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 2 ≤ h) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : m + 4 ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf128 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 16 ≤ H) (u5 : 2 * ep ≤ k) (u6 : 2 ≤ h) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R)) (u8 : a + h = 2 * o + yy) (u9 : a = 1) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m + 4 ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf129 {a h o g1 P wp yy zz e2 k loss R fw x sc chg H : ℤ} (u0 : 0 ≤ P) (u1 : 0 ≤ o) (u2 : 16 ≤ H) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 2 * H ≤ g1) (u5 : 2 ≤ h) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf130 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ zd) (u3 : 16 ≤ H) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 2 * H ≤ g1) (u6 : 2 ≤ h) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R)) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 - H ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : m + 4 ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf131 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg H : ℤ} (u0 : 0 ≤ zd) (u1 : 18 ≤ a + zz + 4 * sc) (u2 : 2 * H ≤ g1) (u3 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R)) (u4 : a = 1) (u5 : fw = wp + (R - g1)) (u6 : g1 - H ≤ chg) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th) (u9 : m + 4 ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th - m - a = 2 * R) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf132 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 16 ≤ H) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 ≤ h) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R)) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf133 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 16 ≤ H) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 ≤ h) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : m + 4 ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf134 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 16 ≤ H) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : 2 ≤ h) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m + 4 ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf135 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 16 ≤ H) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 2 ≤ h) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m + 4 ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf136 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x sc ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 16 ≤ H) (u5 : 18 ≤ a + zz + 4 * sc) (u6 : 2 * H ≤ g1) (u7 : 2 ≤ h) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : ep ≤ th - m) (u12 : fw = wp + (R - g1)) (u13 : g + zd ≤ wp) (u14 : g1 - H ≤ chg) (u15 : loss = -(o + 2 * fw)) (u16 : loss ≤ 2 * m - th) (u17 : o = 2 * e2 + zz) (u18 : sc = k + R - g1) (u19 : th = o + 2 * g) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf137 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc chg H : ℤ} (u0 : 0 ≤ yd) (u1 : 0 ≤ zd) (u2 : 16 ≤ H) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 2 * H ≤ g1) (u5 : 2 ≤ h) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : a = 1) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : m + 4 ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf138 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ m) (u5 : 0 ≤ zd) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf139 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 2 * ep - 2 ≤ k) (u4 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u5 : ep ≤ th - m) (u6 : fw = wp + (R - g1)) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th + 2) (u9 : m ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : th = o + 2 * g) (u12 : wp = g + zd) (u13 : x = e2 + wp) (u14 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf140 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ chg) (u3 : 0 ≤ wp) (u4 : 0 ≤ zd) (u5 : 2 * ep - 2 ≤ k) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th + 2) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - 1 - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf141 {a h o g1 P wp m yy zz e2 k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ chg) (u5 : 0 ≤ m) (u6 : 2 * ep - 2 ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2) (u13 : o = 2 * e2 + zz) (u14 : x = e2 + wp) (u15 : yy ≤ 1) (u16 : zz = 0) : False := by
  omega

private theorem transportLeaf142 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ P) (u4 : 0 ≤ chg) (u5 : 0 ≤ g) (u6 : 0 ≤ yd) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : ep - 1 ≤ a + 2 * R) (u11 : fw = wp + (R - g1)) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : th ≤ 2 * m) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf143 {a o g g1 P wp m zz e2 th k loss R fw x sc pb chg : ℤ} (u0 : -10 ≤ a + zz + 4 * sc) (u1 : 0 ≤ a) (u2 : 0 ≤ chg) (u3 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u4 : P = e2 + 2 * wp) (u5 : fw = wp + (R - g1)) (u6 : g - 1 - R - pb ≤ P) (u7 : g1 = 0) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th + 2) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : pb = 0) (u13 : sc = k + R - g1) (u14 : th - m - 1 - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf144 {h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ P) (u4 : 0 ≤ chg) (u5 : 0 ≤ m) (u6 : 2 * ep - 2 ≤ k) (u7 : 2 * pb - (th - ep - h - 1) = 0) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf145 {a h o g g1 P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ P) (u4 : 0 ≤ chg) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 1) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf146 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ P) (u3 : 0 ≤ chg) (u4 : 0 ≤ m) (u5 : 0 ≤ zd) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf147 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ zd) (u5 : 2 * ep - 2 ≤ k) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : ep - 1 ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf148 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ P) (u3 : 0 ≤ chg) (u4 : 0 ≤ g) (u5 : 0 ≤ zd) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf149 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ m) (u3 : 0 ≤ zd) (u4 : 2 * ep - 2 ≤ k) (u5 : 2 * m ≤ th) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2) (u10 : o = 2 * e2 + zz) (u11 : th = o + 2 * g) (u12 : wp = g + zd) (u13 : x = e2 + wp) (u14 : zz = 1) : False := by
  omega

private theorem transportLeaf150 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 2 * ep - 2 ≤ k) (u4 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u5 : ep ≤ th - m) (u6 : fw = wp + (R - g1)) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th + 2) (u9 : o = 2 * e2 + zz) (u10 : th = o + 2 * g) (u11 : th ≤ 2 * m) (u12 : wp = g + zd) (u13 : x = e2 + wp) (u14 : zz = 1) : False := by
  omega

private theorem transportLeaf151 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H az : ℤ} (u0 : -10 ≤ a + zz + 4 * sc) (u1 : 0 ≤ a) (u2 : 0 ≤ chg) (u3 : 0 ≤ zd) (u4 : 16 * az ≤ 5 * H) (u5 : 16 ≤ H) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u8 : Vv = kr - 2 * x) (u9 : fw = wp + (R - g1)) (u10 : g1 = H) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : zz = 1) : False := by
  have cg34raw : 40*((-1)*a + (1)*o + (1)*g + (-1)*wp + (-1)*m + (-1)*zz + (1)*k + (-2)*kr + (1)*loss + (-1)*R + (2)*fw + (3)*x + (2)*Vv + (-4)*sc + (-5)*H + (13)*az) ≤ (-249:ℤ) := by linarith only [u16, u0, u6, u11, u18, u19, u8, u10, u1, u17, u15, u20, u13, u4, u12, u3, u9, u14, u5]
  have cg34 : (-1)*a + (1)*o + (1)*g + (-1)*wp + (-1)*m + (-1)*zz + (1)*k + (-2)*kr + (1)*loss + (-1)*R + (2)*fw + (3)*x + (2)*Vv + (-4)*sc + (-5)*H + (13)*az ≤ (-7:ℤ) := by
    clear * - cg34raw
    omega
  have cg35raw : 4*((-1)*a + (-1)*sc) ≤ (11:ℤ) := by linarith only [u0, u1, u20]
  have cg35 : (-1)*a + (-1)*sc ≤ (2:ℤ) := by
    clear * - cg35raw
    omega
  have cg36raw : 24*((-1)*a + (1)*o + (3)*g + (2)*g1 + (-2)*wp + (-2)*m + (-1)*k + (1)*loss + (-2)*R + (1)*fw + (-1)*x + (-1)*Vv + (-1)*sc + (-5)*H + (12)*az) ≤ (-425:ℤ) := by linarith only [u14, u20, u16, u6, u19, u9, u17, u15, cg35, u18, u8, u5, u13, u12, u4, u10, u11, u3, cg34]
  have cg36 : (-1)*a + (1)*o + (3)*g + (2)*g1 + (-2)*wp + (-2)*m + (-1)*k + (1)*loss + (-2)*R + (1)*fw + (-1)*x + (-1)*Vv + (-1)*sc + (-5)*H + (12)*az ≤ (-18:ℤ) := by
    clear * - cg36raw
    omega
  have cg37raw : 2*((1)*o + (2)*g + (-2)*m + (-1)*zz + (1)*k + (1)*loss + (1)*R + (2)*x + (2)*Vv + (-2)*sc + (-5)*H + (7)*az) ≤ (-33:ℤ) := by linarith only [u20, u17, u10, u14, u12, u3, u19, u6, u15, u9, u5, u8, u16, u4, u11, u18, cg35, cg36, u13]
  have cg37 : (1)*o + (2)*g + (-2)*m + (-1)*zz + (1)*k + (1)*loss + (1)*R + (2)*x + (2)*Vv + (-2)*sc + (-5)*H + (7)*az ≤ (-17:ℤ) := by
    clear * - cg37raw
    omega
  have cg39raw : 202*((-1)*a + (1)*g + (-23)*g1 + (1)*zd + (-1)*wp + (-2)*m + (12)*zz + (-2)*e2 + (1)*th + (3)*k + (1)*kr + (5)*loss + (24)*R + (-2)*fw + (53)*x + (4)*Vv + (-3)*sc + (1)*chg + (-4)*H + (3)*az) ≤ (-7233:ℤ) := by linarith only [u16, u8, u11, u10, u9, u2, u17, u7, u19, u13, u12, cg37, u6, u20, u15, u1, u18, u3, u14, cg35]
  have cg39 : (-1)*a + (1)*g + (-23)*g1 + (1)*zd + (-1)*wp + (-2)*m + (12)*zz + (-2)*e2 + (1)*th + (3)*k + (1)*kr + (5)*loss + (24)*R + (-2)*fw + (53)*x + (4)*Vv + (-3)*sc + (1)*chg + (-4)*H + (3)*az ≤ (-36:ℤ) := by
    clear * - cg39raw
    omega
  have cg40raw : 556*((-3)*a + (2)*g + (-21)*g1 + (2)*zd + (-3)*wp + (-4)*m + (10)*zz + (-3)*e2 + (2)*th + (4)*k + (5)*loss + (21)*R + (-2)*fw + (50)*x + (5)*Vv + (-5)*sc + (-4)*H + (2)*az) ≤ (-17421:ℤ) := by linarith only [u17, u1, u14, u10, u9, u20, u18, u8, cg39, u6, u12, u15, u11, u19, u13, u16, u3, u2, cg37, cg35]
  have cg40 : (-3)*a + (2)*g + (-21)*g1 + (2)*zd + (-3)*wp + (-4)*m + (10)*zz + (-3)*e2 + (2)*th + (4)*k + (5)*loss + (21)*R + (-2)*fw + (50)*x + (5)*Vv + (-5)*sc + (-4)*H + (2)*az ≤ (-32:ℤ) := by
    clear * - cg40raw
    omega
  have cg41raw : 61*((-3)*a + (2)*o + (5)*g + (-23)*g1 + (1)*zd + (-2)*wp + (-5)*m + (13)*zz + (-1)*e2 + (1)*th + (5)*k + (-1)*kr + (7)*loss + (23)*R + (47)*x + (2)*Vv + (-5)*sc + (-5)*H + (9)*az) ≤ (-2166:ℤ) := by linarith only [u16, u6, u14, u3, u9, u19, u12, cg40, u18, u10, u20, u15, u2, u7, u8, u17, u11, cg35, u13, cg37]
  have cg41 : (-3)*a + (2)*o + (5)*g + (-23)*g1 + (1)*zd + (-2)*wp + (-5)*m + (13)*zz + (-1)*e2 + (1)*th + (5)*k + (-1)*kr + (7)*loss + (23)*R + (47)*x + (2)*Vv + (-5)*sc + (-5)*H + (9)*az ≤ (-36:ℤ) := by
    clear * - cg41raw
    omega
  have cg42raw : 2*((-2)*a + (1)*g + (-23)*g1 + (-1)*wp + (-2)*m + (14)*zz + (-1)*e2 + (1)*th + (4)*k + (5)*loss + (23)*R + (-1)*fw + (48)*x + (1)*Vv + (-3)*sc + (1)*chg + (-2)*H + (3)*az) ≤ (-55:ℤ) := by linarith only [u6, u3, u19, cg40, u20, u15, u7, cg35]
  have cg42 : (-2)*a + (1)*g + (-23)*g1 + (-1)*wp + (-2)*m + (14)*zz + (-1)*e2 + (1)*th + (4)*k + (5)*loss + (23)*R + (-1)*fw + (48)*x + (1)*Vv + (-3)*sc + (1)*chg + (-2)*H + (3)*az ≤ (-28:ℤ) := by
    clear * - cg42raw
    omega
  have cg43raw : 419*((-2)*a + (2)*o + (3)*g + (-10)*g1 + (1)*zd + (-2)*wp + (-2)*m + (6)*zz + (-1)*e2 + (2)*k + (1)*kr + (4)*loss + (11)*R + (2)*fw + (25)*x + (2)*Vv + (-4)*sc + (-5)*H + (4)*az) ≤ (-13681:ℤ) := by linarith only [u11, u10, u9, u14, u15, u17, u20, u5, u18, cg37, cg36, u19, u16, u2, u12, cg42, u8, u3, u6, cg35]
  have cg43 : (-2)*a + (2)*o + (3)*g + (-10)*g1 + (1)*zd + (-2)*wp + (-2)*m + (6)*zz + (-1)*e2 + (2)*k + (1)*kr + (4)*loss + (11)*R + (2)*fw + (25)*x + (2)*Vv + (-4)*sc + (-5)*H + (4)*az ≤ (-33:ℤ) := by
    clear * - cg43raw
    omega
  have cg44raw : 410*((-2)*a + (2)*o + (3)*g + (-6)*g1 + (-1)*zd + (1)*wp + (-2)*m + (3)*zz + (2)*kr + (2)*loss + (4)*R + (5)*x + (-2)*Vv + (-1)*sc + (-5)*H + (19)*az) ≤ (-3469:ℤ) := by linarith only [u18, u1, u11, u8, u9, u16, u12, u17, u15, cg41, u3, cg37, u10, u20, u6, u4, u14, u19, cg35]
  have cg44 : (-2)*a + (2)*o + (3)*g + (-6)*g1 + (-1)*zd + (1)*wp + (-2)*m + (3)*zz + (2)*kr + (2)*loss + (4)*R + (5)*x + (-2)*Vv + (-1)*sc + (-5)*H + (19)*az ≤ (-9:ℤ) := by
    clear * - cg44raw
    omega
  have cg45raw : 92*((-4)*a + (2)*o + (3)*g + (-28)*g1 + (-1)*zd + (-2)*wp + (-5)*m + (17)*zz + (-3)*e2 + (2)*th + (5)*k + (3)*kr + (8)*loss + (29)*R + (56)*x + (-1)*Vv + (-6)*sc + (-8)*H + (13)*az) ≤ (-4907:ℤ) := by linarith only [cg35, u10, u20, u18, u17, u15, u19, u14, u8, u9, u2, u16, u13, u3, cg43, u6, cg44, u12, cg42, u11]
  have cg45 : (-4)*a + (2)*o + (3)*g + (-28)*g1 + (-1)*zd + (-2)*wp + (-5)*m + (17)*zz + (-3)*e2 + (2)*th + (5)*k + (3)*kr + (8)*loss + (29)*R + (56)*x + (-1)*Vv + (-6)*sc + (-8)*H + (13)*az ≤ (-54:ℤ) := by
    clear * - cg45raw
    omega
  have cg46raw : 920*((-3)*a + (2)*o + (5)*g + (-14)*g1 + (-3)*wp + (-7)*m + (7)*zz + (-2)*e2 + (2)*th + (4)*k + (1)*kr + (6)*loss + (16)*R + (36)*x + (3)*Vv + (-7)*sc + (-11)*H + (14)*az) ≤ (-44913:ℤ) := by linarith only [u16, u8, u11, cg45, u6, u12, u17, u20, cg37, u18, u15, cg36, u10, u9, u14, u13, u3, cg35, u19]
  have cg46 : (-3)*a + (2)*o + (5)*g + (-14)*g1 + (-3)*wp + (-7)*m + (7)*zz + (-2)*e2 + (2)*th + (4)*k + (1)*kr + (6)*loss + (16)*R + (36)*x + (3)*Vv + (-7)*sc + (-11)*H + (14)*az ≤ (-49:ℤ) := by
    clear * - cg46raw
    omega
  have cg47raw : 246*((-4)*a + (4)*o + (8)*g + (-15)*g1 + (-1)*zd + (-1)*wp + (-8)*m + (7)*zz + (1)*th + (3)*k + (3)*kr + (7)*loss + (15)*R + (1)*fw + (33)*x + (4)*Vv + (-8)*sc + (-14)*H + (27)*az) ≤ (-11197:ℤ) := by linarith only [u9, u17, u8, u15, u12, u13, cg44, u3, u16, u20, u14, u10, u11, cg46, cg37, u18, u6, cg35, u19]
  have cg47 : (-4)*a + (4)*o + (8)*g + (-15)*g1 + (-1)*zd + (-1)*wp + (-8)*m + (7)*zz + (1)*th + (3)*k + (3)*kr + (7)*loss + (15)*R + (1)*fw + (33)*x + (4)*Vv + (-8)*sc + (-14)*H + (27)*az ≤ (-46:ℤ) := by
    clear * - cg47raw
    omega
  have cg49raw : 746*((-4)*a + (4)*o + (5)*g + (-14)*g1 + (-2)*zd + (-8)*m + (7)*zz + (-1)*e2 + (2)*th + (2)*k + (1)*kr + (8)*loss + (14)*R + (2)*fw + (30)*x + (3)*Vv + (-6)*sc + (-13)*H + (30)*az) ≤ (-25605:ℤ) := by linarith only [u14, u18, u13, u19, u15, u6, u17, u20, u10, u8, cg47, u11, u9, cg44, u16, u12, cg35, cg45, u3]
  have cg49 : (-4)*a + (4)*o + (5)*g + (-14)*g1 + (-2)*zd + (-8)*m + (7)*zz + (-1)*e2 + (2)*th + (2)*k + (1)*kr + (8)*loss + (14)*R + (2)*fw + (30)*x + (3)*Vv + (-6)*sc + (-13)*H + (30)*az ≤ (-35:ℤ) := by
    clear * - cg49raw
    omega
  have cg52raw : 3*((-4)*a + (4)*o + (3)*g + (-9)*g1 + (-2)*zd + (-6)*m + (4)*zz + (-2)*e2 + (2)*th + (1)*k + (2)*kr + (6)*loss + (8)*R + (3)*fw + (20)*x + (2)*Vv + (-5)*sc + (-9)*H + (20)*az) ≤ (-64:ℤ) := by linarith only [u10, u18, u16, u12, u11, cg49, u9, u14, cg35, u15, u3]
  have cg52 : (-4)*a + (4)*o + (3)*g + (-9)*g1 + (-2)*zd + (-6)*m + (4)*zz + (-2)*e2 + (2)*th + (1)*k + (2)*kr + (6)*loss + (8)*R + (3)*fw + (20)*x + (2)*Vv + (-5)*sc + (-9)*H + (20)*az ≤ (-22:ℤ) := by
    clear * - cg52raw
    omega
  have cg53raw : 151*((-5)*a + (4)*o + (3)*g + (-17)*g1 + (-4)*zd + (1)*wp + (-5)*m + (9)*zz + (-1)*e2 + (1)*th + (3)*k + (7)*loss + (16)*R + (3)*fw + (33)*x + (-1)*Vv + (-8)*sc + (-10)*H + (29)*az) ≤ (-2781:ℤ) := by linarith only [u16, u7, u3, u19, u11, u9, cg35, u17, u2, u6, u18, u15, u0, u10, u20, u4, cg52, u8]
  have cg53 : (-5)*a + (4)*o + (3)*g + (-17)*g1 + (-4)*zd + (1)*wp + (-5)*m + (9)*zz + (-1)*e2 + (1)*th + (3)*k + (7)*loss + (16)*R + (3)*fw + (33)*x + (-1)*Vv + (-8)*sc + (-10)*H + (29)*az ≤ (-19:ℤ) := by
    clear * - cg53raw
    omega
  have cg57raw : 483*((-2)*a + (2)*o + (2)*g + (-14)*g1 + (-1)*zd + (-2)*m + (7)*zz + (-3)*e2 + (2)*k + (1)*kr + (3)*loss + (13)*R + (-1)*fw + (32)*x + (3)*Vv + (-4)*sc + (-2)*H + (2)*az) ≤ (-5431:ℤ) := by linarith only [u10, u3, u11, u16, u14, u18, u8, u9, u2, u19, u7, u12, u13, u15, cg52, u6, cg35, u20, u17, cg53]
  have cg57 : (-2)*a + (2)*o + (2)*g + (-14)*g1 + (-1)*zd + (-2)*m + (7)*zz + (-3)*e2 + (2)*k + (1)*kr + (3)*loss + (13)*R + (-1)*fw + (32)*x + (3)*Vv + (-4)*sc + (-2)*H + (2)*az ≤ (-12:ℤ) := by
    clear * - cg57raw
    omega
  have cg58raw : 2*((-1)*a + (-1)*g1 + (-1)*zd + (1)*wp + (-2)*m + (-1)*e2 + (1)*th + (1)*kr + (-2)*fw + (-1)*sc) ≤ (7:ℤ) := by linarith only [u3, u11, u16, u14, u18, u9, u12, u13, u15, cg35, u20, u17]
  have cg58 : (-1)*a + (-1)*g1 + (-1)*zd + (1)*wp + (-2)*m + (-1)*e2 + (1)*th + (1)*kr + (-2)*fw + (-1)*sc ≤ (3:ℤ) := by
    clear * - cg58raw
    omega
  linarith only [cg35, cg57, cg58, u0, u10, u11, u12, u14, u15, u16, u17, u18, u19, u2, u20, u3, u4, u6, u7, u8, u9]

private theorem transportLeaf152 {o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc pb chg H az : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ zd) (u2 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u3 : 6 * H ≤ 16 * az) (u4 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u5 : P = e2 + 2 * wp) (u6 : Vv = kr - 2 * x) (u7 : fw = wp + (R - g1)) (u8 : g - 1 - R - pb ≤ P) (u9 : g1 = H) (u10 : k = 2 * kr) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th + 2) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : pb = 0) (u16 : sc = k + R - g1) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf153 {h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ chg) (u3 : 0 ≤ zd) (u4 : 2 * pb - (th - ep - h - 1) = 0) (u5 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u6 : 6 * H ≤ 16 * az) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : Vv = kr - 2 * x) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = H) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th + 2) (u16 : m ≤ 2 * th) (u17 : o = 2 * e2 + zz) (u18 : sc = k + R - g1) (u19 : th = o + 2 * g) (u20 : wp = g + zd) (u21 : x = e2 + wp) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf154 {a h o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ a) (u4 : 0 ≤ chg) (u5 : 0 ≤ th - ep - h - 1) (u6 : 0 ≤ zd) (u7 : 16 * az ≤ 5 * H) (u8 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u9 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u10 : Vv = kr - 2 * x) (u11 : fw = wp + (R - g1)) (u12 : g1 = H) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th + 2) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th - m - 1 - a = 2 * R) (u19 : th = o + 2 * g) (u20 : wp = g + zd) (u21 : x = e2 + wp) (u22 : zz = 1) : False := by
  have cg36raw : 96*((-1)*a + (-16)*g1 + (-1)*zd + (-1)*wp + (-1)*m + (12)*zz + (1)*e2 + (2)*k + (1)*kr + (5)*loss + (16)*R + (2)*fw + (30)*x + (-3)*Vv + (1)*chg + (3)*az) ≤ (-1375:ℤ) := by linarith only [u22, u20, u21, u8, u10, u9, u5, u1, u17, u4, u16, u13, u11, u6, u15, u14, u19, u3, u2, u0]
  have cg36 : (-1)*a + (-16)*g1 + (-1)*zd + (-1)*wp + (-1)*m + (12)*zz + (1)*e2 + (2)*k + (1)*kr + (5)*loss + (16)*R + (2)*fw + (30)*x + (-3)*Vv + (1)*chg + (3)*az ≤ (-15:ℤ) := by
    clear * - cg36raw
    omega
  have cg37raw : 2*((-1)*o + (-1)*g + (1)*m + (1)*e2 + (1)*R + (-2)*sc + (-1)*ep) ≤ (9:ℤ) := by linarith only [u18, u1, u16, u19, u2]
  have cg37 : (-1)*o + (-1)*g + (1)*m + (1)*e2 + (1)*R + (-2)*sc + (-1)*ep ≤ (4:ℤ) := by
    clear * - cg37raw
    omega
  have cg38raw : 32*((-2)*a + (1)*o + (2)*g + (-8)*g1 + (-1)*zd + (-1)*wp + (-2)*m + (6)*zz + (-1)*e2 + (2)*kr + (3)*loss + (7)*R + (12)*x + (-4)*Vv + (1)*sc + (-1)*ep + (5)*az) ≤ (-169:ℤ) := by linarith only [cg37, u4, u15, u21, u2, u20, u18, u8, u14, u22, u13, u6, u17, u19, u16, u11, cg36, u10, u3, u5, u0]
  have cg38 : (-2)*a + (1)*o + (2)*g + (-8)*g1 + (-1)*zd + (-1)*wp + (-2)*m + (6)*zz + (-1)*e2 + (2)*kr + (3)*loss + (7)*R + (12)*x + (-4)*Vv + (1)*sc + (-1)*ep + (5)*az ≤ (-6:ℤ) := by
    clear * - cg38raw
    omega
  have cg52raw : 2*((-1)*a + (-1)*g + (-1)*zz + (-1)*e2 + (1)*th + (-1)*R + (-1)*sc + (-1)*ep) ≤ (5:ℤ) := by linarith only [u22, u16, u19, cg37, u3, u2, u18]
  have cg52 : (-1)*a + (-1)*g + (-1)*zz + (-1)*e2 + (1)*th + (-1)*R + (-1)*sc + (-1)*ep ≤ (2:ℤ) := by
    clear * - cg52raw
    omega
  have cg54raw : 25*((-3)*a + (2)*o + (3)*g + (-8)*g1 + (-2)*zd + (-2)*wp + (-2)*m + (5)*zz + (-3)*e2 + (-1)*th + (1)*k + (3)*loss + (7)*R + (13)*x + (-4)*Vv + (-1)*ep + (6)*az) ≤ (-108:ℤ) := by linarith only [cg36, u20, u16, u6, u11, u13, u22, u3, u17, u19, u10, u4, u14, u8, cg38, u21, u5, u15, u18, u0, cg52]
  have cg54 : (-3)*a + (2)*o + (3)*g + (-8)*g1 + (-2)*zd + (-2)*wp + (-2)*m + (5)*zz + (-3)*e2 + (-1)*th + (1)*k + (3)*loss + (7)*R + (13)*x + (-4)*Vv + (-1)*ep + (6)*az ≤ (-5:ℤ) := by
    clear * - cg54raw
    omega
  have cg55raw : 17*((-3)*a + (1)*o + (-6)*g1 + (-3)*zd + (-2)*wp + (-2)*m + (5)*zz + (-4)*e2 + (-1)*th + (2)*kr + (3)*loss + (7)*R + (11)*x + (-4)*Vv + (-5)*H + (19)*az) ≤ (-47:ℤ) := by linarith only [u8, u13, u0, u17, u18, u14, u15, u11, u20, cg54, u6, u22, u16, u10, u12, u19, u21, u7, u3, u5, cg52]
  have cg55 : (-3)*a + (1)*o + (-6)*g1 + (-3)*zd + (-2)*wp + (-2)*m + (5)*zz + (-4)*e2 + (-1)*th + (2)*kr + (3)*loss + (7)*R + (11)*x + (-4)*Vv + (-5)*H + (19)*az ≤ (-3:ℤ) := by
    clear * - cg55raw
    omega
  have cg56raw : 29*((1)*g + (-2)*g1 + (-1)*zd + (-1)*m + (-1)*th + (1)*k + (1)*loss + (4)*R + (-1)*fw + (3)*x + (-1)*sc + (-1)*H + (2)*az) ≤ (-27:ℤ) := by linarith only [u21, u20, u6, u17, u22, u18, u12, u10, u13, u11, u19, u16, cg52, u8, u15, cg55, u14, u5, u3, u0]
  have cg56 : (1)*g + (-2)*g1 + (-1)*zd + (-1)*m + (-1)*th + (1)*k + (1)*loss + (4)*R + (-1)*fw + (3)*x + (-1)*sc + (-1)*H + (2)*az ≤ (-1:ℤ) := by
    clear * - cg56raw
    omega
  have cg58raw : 3*((-1)*a + (-1)*o + (1)*g + (-1)*g1 + (-2)*zd + (1)*wp + (-1)*m + (1)*e2 + (-1)*th + (2)*R + (-3)*fw + (-1)*x + (-2)*Vv + (-1)*H + (4)*az) ≤ (1:ℤ) := by linarith only [u3, u8, u14, cg56, u19, u22, u21, u11, u12, u6, u15, u5, u16, u0, cg52, u17]
  have cg58 : (-1)*a + (-1)*o + (1)*g + (-1)*g1 + (-2)*zd + (1)*wp + (-1)*m + (1)*e2 + (-1)*th + (2)*R + (-3)*fw + (-1)*x + (-2)*Vv + (-1)*H + (4)*az ≤ (0:ℤ) := by
    clear * - cg58raw
    omega
  have cg60raw : 4*((-4)*a + (3)*g + (-9)*g1 + (-3)*zd + (-2)*wp + (-3)*m + (3)*zz + (-2)*e2 + (-1)*th + (3)*k + (-2)*kr + (3)*loss + (9)*R + (-3)*fw + (16)*x + (-2)*Vv + (-3)*sc + (-3)*ep + (-5)*H + (19)*az) ≤ (-9:ℤ) := by linarith only [u19, u21, u16, cg52, cg56, u7, u14, u17, u12, u22, u13, u11, u10, u15, u20, u8, cg58, u18, u2, cg54]
  have cg60 : (-4)*a + (3)*g + (-9)*g1 + (-3)*zd + (-2)*wp + (-3)*m + (3)*zz + (-2)*e2 + (-1)*th + (3)*k + (-2)*kr + (3)*loss + (9)*R + (-3)*fw + (16)*x + (-2)*Vv + (-3)*sc + (-3)*ep + (-5)*H + (19)*az ≤ (-3:ℤ) := by
    clear * - cg60raw
    omega
  have cg61raw : 63*((-1)*a + (2)*o + (1)*g + (-26)*g1 + (-1)*zd + (-1)*wp + (-1)*m + (14)*zz + (-2)*e2 + (-1)*th + (4)*k + (1)*kr + (7)*loss + (26)*R + (2)*fw + (55)*x + (1)*Vv + (-3)*sc + (-1)*ep + (1)*chg) ≤ (-1541:ℤ) := by linarith only [u16, u11, u9, u19, cg52, u5, u12, u8, u17, u22, u10, u20, u21, u4, u18, u15, u6, cg60, cg54, u13, u14, u0]
  have cg61 : (-1)*a + (2)*o + (1)*g + (-26)*g1 + (-1)*zd + (-1)*wp + (-1)*m + (14)*zz + (-2)*e2 + (-1)*th + (4)*k + (1)*kr + (7)*loss + (26)*R + (2)*fw + (55)*x + (1)*Vv + (-3)*sc + (-1)*ep + (1)*chg ≤ (-25:ℤ) := by
    clear * - cg61raw
    omega
  have cg62raw : 27*((-4)*a + (1)*g + (-14)*g1 + (-4)*zd + (1)*wp + (-5)*m + (4)*zz + (-2)*e2 + (3)*k + (4)*loss + (12)*R + (-4)*fw + (21)*x + (-3)*Vv + (-3)*sc + (-1)*ep + (-2)*H + (10)*az) ≤ (-161:ℤ) := by linarith only [u19, u18, u22, u14, u10, u21, u16, u17, u8, u12, u11, u0, u15, u20, u6, cg58, cg61, u13, cg52, u4, u5, cg60]
  have cg62 : (-4)*a + (1)*g + (-14)*g1 + (-4)*zd + (1)*wp + (-5)*m + (4)*zz + (-2)*e2 + (3)*k + (4)*loss + (12)*R + (-4)*fw + (21)*x + (-3)*Vv + (-3)*sc + (-1)*ep + (-2)*H + (10)*az ≤ (-6:ℤ) := by
    clear * - cg62raw
    omega
  have cg63raw : 24*((-4)*a + (2)*o + (3)*g + (-29)*g1 + (-3)*zd + (-2)*wp + (-4)*m + (13)*zz + (-4)*e2 + (6)*k + (7)*loss + (25)*R + (-1)*fw + (51)*x + (-4)*Vv + (-4)*sc + (-2)*ep + (8)*az) ≤ (-539:ℤ) := by linarith only [u21, u12, u18, u11, u8, u17, cg62, u20, u16, u14, u10, u15, cg61, u6, u19, cg52, u13, u22, u4, cg60]
  have cg63 : (-4)*a + (2)*o + (3)*g + (-29)*g1 + (-3)*zd + (-2)*wp + (-4)*m + (13)*zz + (-4)*e2 + (6)*k + (7)*loss + (25)*R + (-1)*fw + (51)*x + (-4)*Vv + (-4)*sc + (-2)*ep + (8)*az ≤ (-23:ℤ) := by
    clear * - cg63raw
    omega
  have cg65raw : 2*((-3)*a + (1)*o + (2)*g + (-20)*g1 + (-3)*zd + (-1)*wp + (-4)*m + (9)*zz + (-3)*e2 + (4)*k + (1)*kr + (5)*loss + (18)*R + (-2)*fw + (35)*x + (-3)*Vv + (-3)*sc + (-1)*ep + (-1)*H + (7)*az) ≤ (-29:ℤ) := by linarith only [u18, u11, u8, u17, cg62, u20, u16, u14, u10, u15, cg61, u6, u19, u4]
  have cg65 : (-3)*a + (1)*o + (2)*g + (-20)*g1 + (-3)*zd + (-1)*wp + (-4)*m + (9)*zz + (-3)*e2 + (4)*k + (1)*kr + (5)*loss + (18)*R + (-2)*fw + (35)*x + (-3)*Vv + (-3)*sc + (-1)*ep + (-1)*H + (7)*az ≤ (-15:ℤ) := by
    clear * - cg65raw
    omega
  have cg67raw : 9*((-11)*a + (4)*o + (9)*g + (-37)*g1 + (-6)*zd + (-6)*wp + (-9)*m + (15)*zz + (-8)*e2 + (-1)*th + (9)*k + (-2)*kr + (11)*loss + (31)*R + (-3)*fw + (64)*x + (-7)*Vv + (-8)*sc + (-6)*ep + (-4)*H + (27)*az) ≤ (-181:ℤ) := by linarith only [u18, u19, cg65, u20, u10, u12, u16, cg63, u3, u14, u15, u22, cg60, u13, u17, cg54, u11, cg52, u21, u8]
  have cg67 : (-11)*a + (4)*o + (9)*g + (-37)*g1 + (-6)*zd + (-6)*wp + (-9)*m + (15)*zz + (-8)*e2 + (-1)*th + (9)*k + (-2)*kr + (11)*loss + (31)*R + (-3)*fw + (64)*x + (-7)*Vv + (-8)*sc + (-6)*ep + (-4)*H + (27)*az ≤ (-21:ℤ) := by
    clear * - cg67raw
    omega
  have cg68raw : 3*((-8)*a + (3)*o + (7)*g + (-34)*g1 + (-4)*zd + (-4)*wp + (-7)*m + (14)*zz + (-5)*e2 + (-1)*th + (8)*k + (-2)*kr + (10)*loss + (30)*R + (-2)*fw + (60)*x + (-5)*Vv + (-6)*sc + (-4)*ep + (-3)*H + (19)*az) ≤ (-70:ℤ) := by linarith only [u19, cg65, u20, u10, u12, u16, cg63, u3, u14, u15, u22, cg60, u13, u17, cg54, u11, cg52, u21, u8]
  have cg68 : (-8)*a + (3)*o + (7)*g + (-34)*g1 + (-4)*zd + (-4)*wp + (-7)*m + (14)*zz + (-5)*e2 + (-1)*th + (8)*k + (-2)*kr + (10)*loss + (30)*R + (-2)*fw + (60)*x + (-5)*Vv + (-6)*sc + (-4)*ep + (-3)*H + (19)*az ≤ (-24:ℤ) := by
    clear * - cg68raw
    omega
  have cg70raw : 36*((-15)*a + (6)*o + (11)*g + (-48)*g1 + (-7)*zd + (-8)*wp + (-13)*m + (19)*zz + (-10)*e2 + (13)*k + (-4)*kr + (16)*loss + (40)*R + (-1)*fw + (86)*x + (-7)*Vv + (-12)*sc + (-8)*ep + (-5)*H + (31)*az) ≤ (-907:ℤ) := by linarith only [u12, u21, u11, u15, cg67, u8, u17, u14, cg68, u10, u18, u19, u13, u20, u16, u3, cg58, u22, cg52]
  have cg70 : (-15)*a + (6)*o + (11)*g + (-48)*g1 + (-7)*zd + (-8)*wp + (-13)*m + (19)*zz + (-10)*e2 + (13)*k + (-4)*kr + (16)*loss + (40)*R + (-1)*fw + (86)*x + (-7)*Vv + (-12)*sc + (-8)*ep + (-5)*H + (31)*az ≤ (-26:ℤ) := by
    clear * - cg70raw
    omega
  have cg73raw : 5*((-6)*a + (2)*o + (5)*g + (-19)*g1 + (-3)*zd + (-4)*wp + (-6)*m + (8)*zz + (-3)*e2 + (6)*k + (-3)*kr + (7)*loss + (16)*R + (34)*x + (-3)*Vv + (-5)*sc + (-3)*ep + (-5)*H + (22)*az) ≤ (-46:ℤ) := by linarith only [u14, u16, u13, u19, u5, u20, u15, u11, cg70, u18, u6, u10, u0, cg52, u7]
  have cg73 : (-6)*a + (2)*o + (5)*g + (-19)*g1 + (-3)*zd + (-4)*wp + (-6)*m + (8)*zz + (-3)*e2 + (6)*k + (-3)*kr + (7)*loss + (16)*R + (34)*x + (-3)*Vv + (-5)*sc + (-3)*ep + (-5)*H + (22)*az ≤ (-10:ℤ) := by
    clear * - cg73raw
    omega
  have cg75raw : 5*((-2)*a + (2)*o + (3)*g + (-12)*g1 + (-2)*zd + (-2)*wp + (-4)*m + (6)*zz + (-2)*e2 + (3)*k + (5)*loss + (11)*R + (1)*fw + (19)*x + (-3)*Vv + (-2)*sc + (-1)*ep + (-1)*H + (8)*az) ≤ (-31:ℤ) := by linarith only [u11, u20, u21, u22, u8, u15, u19, u6, u14, u18, u12, u13, u10, cg65, cg73]
  have cg75 : (-2)*a + (2)*o + (3)*g + (-12)*g1 + (-2)*zd + (-2)*wp + (-4)*m + (6)*zz + (-2)*e2 + (3)*k + (5)*loss + (11)*R + (1)*fw + (19)*x + (-3)*Vv + (-2)*sc + (-1)*ep + (-1)*H + (8)*az ≤ (-7:ℤ) := by
    clear * - cg75raw
    omega
  have cg76raw : 39*((-4)*a + (2)*o + (5)*g + (-10)*g1 + (-2)*zd + (-4)*m + (3)*zz + (-2)*e2 + (-1)*th + (1)*k + (1)*kr + (4)*loss + (10)*R + (-3)*fw + (19)*x + (-1)*Vv + (-3)*sc + (-2)*ep + (-7)*H + (20)*az) ≤ (-128:ℤ) := by linarith only [u14, u12, u17, u13, u22, cg58, u21, u20, u19, u5, u7, u18, u10, cg73, u0, cg52, u16, u8, cg75, u6, u11]
  have cg76 : (-4)*a + (2)*o + (5)*g + (-10)*g1 + (-2)*zd + (-4)*m + (3)*zz + (-2)*e2 + (-1)*th + (1)*k + (1)*kr + (4)*loss + (10)*R + (-3)*fw + (19)*x + (-1)*Vv + (-3)*sc + (-2)*ep + (-7)*H + (20)*az ≤ (-4:ℤ) := by
    clear * - cg76raw
    omega
  have cg77raw : 6*((1)*o + (3)*g + (1)*g1 + (-1)*wp + (1)*e2 + (-2)*th + (-2)*kr + (1)*loss + (1)*R + (1)*fw + (3)*x + (1)*Vv + (-1)*H + (1)*az) ≤ (-1:ℤ) := by linarith only [cg76, u21, u0, u19, cg58, u16, u17, u13, cg52, u8, u14, u6, u5, u20, u10, u11, u18, u15, u22, u12]
  have cg77 : (1)*o + (3)*g + (1)*g1 + (-1)*wp + (1)*e2 + (-2)*th + (-2)*kr + (1)*loss + (1)*R + (1)*fw + (3)*x + (1)*Vv + (-1)*H + (1)*az ≤ (-1:ℤ) := by
    clear * - cg77raw
    omega
  have cg88raw : 113*((-1)*a + (1)*o + (3)*g + (-13)*g1 + (-2)*wp + (-1)*m + (8)*zz + (2)*e2 + (-1)*th + (2)*k + (-2)*kr + (5)*loss + (14)*R + (3)*fw + (32)*x + (1)*Vv + (-4)*sc + (1)*chg + (-4)*H + (12)*az) ≤ (-648:ℤ) := by linarith only [u18, u20, u14, u13, u19, u9, u16, u21, u11, u10, u17, u7, u15, u6, cg77, u1, u8, u12, u22, u4]
  have cg88 : (-1)*a + (1)*o + (3)*g + (-13)*g1 + (-2)*wp + (-1)*m + (8)*zz + (2)*e2 + (-1)*th + (2)*k + (-2)*kr + (5)*loss + (14)*R + (3)*fw + (32)*x + (1)*Vv + (-4)*sc + (1)*chg + (-4)*H + (12)*az ≤ (-6:ℤ) := by
    clear * - cg88raw
    omega
  have cg89raw : 56*((-1)*a + (-1)*o + (1)*g + (-23)*g1 + (-1)*zd + (2)*wp + (-1)*m + (14)*zz + (3)*e2 + (3)*k + (-1)*kr + (4)*loss + (21)*R + (-2)*fw + (47)*x + (1)*Vv + (-1)*sc + (1)*chg + (-3)*H + (11)*az) ≤ (-1237:ℤ) := by linarith only [cg77, u9, u21, u8, u6, u18, u14, u10, u12, u20, u22, u16, u13, u17, u4, u7, u11, u19, cg88]
  have cg89 : (-1)*a + (-1)*o + (1)*g + (-23)*g1 + (-1)*zd + (2)*wp + (-1)*m + (14)*zz + (3)*e2 + (3)*k + (-1)*kr + (4)*loss + (21)*R + (-2)*fw + (47)*x + (1)*Vv + (-1)*sc + (1)*chg + (-3)*H + (11)*az ≤ (-23:ℤ) := by
    clear * - cg89raw
    omega
  have cg90raw : 4*((-1)*a + (3)*g + (-19)*g1 + (-1)*wp + (-1)*m + (10)*zz + (3)*e2 + (-1)*th + (4)*k + (-4)*kr + (5)*loss + (19)*R + (1)*fw + (45)*x + (4)*Vv + (-5)*sc + (1)*chg + (-6)*H + (17)*az) ≤ (-49:ℤ) := by linarith only [u9, u21, u8, u6, u18, u14, u10, u12, u20, u22, u16, u13, u17, u4, u7, u11, u19, cg88]
  have cg90 : (-1)*a + (3)*g + (-19)*g1 + (-1)*wp + (-1)*m + (10)*zz + (3)*e2 + (-1)*th + (4)*k + (-4)*kr + (5)*loss + (19)*R + (1)*fw + (45)*x + (4)*Vv + (-5)*sc + (1)*chg + (-6)*H + (17)*az ≤ (-13:ℤ) := by
    clear * - cg90raw
    omega
  have cg92raw : 2*((-1)*a + (3)*g + (-9)*g1 + (-1)*wp + (-1)*m + (5)*zz + (3)*e2 + (-1)*th + (2)*k + (-3)*kr + (3)*loss + (9)*R + (1)*fw + (26)*x + (4)*Vv + (-3)*sc + (-6)*H + (15)*az) ≤ (-13:ℤ) := by linarith only [u4, u6, cg77, u18, u8, cg90, u7, u16]
  have cg92 : (-1)*a + (3)*g + (-9)*g1 + (-1)*wp + (-1)*m + (5)*zz + (3)*e2 + (-1)*th + (2)*k + (-3)*kr + (3)*loss + (9)*R + (1)*fw + (26)*x + (4)*Vv + (-3)*sc + (-6)*H + (15)*az ≤ (-7:ℤ) := by
    clear * - cg92raw
    omega
  have cg93raw : 43*((-2)*a + (1)*o + (4)*g + (-17)*g1 + (-2)*zd + (-1)*wp + (-2)*m + (11)*zz + (3)*e2 + (-1)*th + (3)*k + (-2)*kr + (5)*loss + (15)*R + (2)*fw + (38)*x + (-2)*sc + (-6)*H + (20)*az) ≤ (-693:ℤ) := by linarith only [u15, cg92, u22, u12, u16, u11, u8, u4, u21, u19, u6, u20, cg77, u14, cg89, u13, u17, u10, u1, u18]
  have cg93 : (-2)*a + (1)*o + (4)*g + (-17)*g1 + (-2)*zd + (-1)*wp + (-2)*m + (11)*zz + (3)*e2 + (-1)*th + (3)*k + (-2)*kr + (5)*loss + (15)*R + (2)*fw + (38)*x + (-2)*sc + (-6)*H + (20)*az ≤ (-17:ℤ) := by
    clear * - cg93raw
    omega
  have cg94raw : 18*((-1)*a + (2)*o + (3)*g + (-17)*g1 + (-1)*zd + (-1)*wp + (-1)*m + (11)*zz + (-1)*th + (1)*k + (1)*kr + (5)*loss + (16)*R + (2)*fw + (37)*x + (1)*chg + (-5)*H + (18)*az) ≤ (-313:ℤ) := by linarith only [u22, u21, u19, u13, u15, u16, u11, u12, u17, u3, u9, u6, cg93, u20, u7, u18, u14]
  have cg94 : (-1)*a + (2)*o + (3)*g + (-17)*g1 + (-1)*zd + (-1)*wp + (-1)*m + (11)*zz + (-1)*th + (1)*k + (1)*kr + (5)*loss + (16)*R + (2)*fw + (37)*x + (1)*chg + (-5)*H + (18)*az ≤ (-18:ℤ) := by
    clear * - cg94raw
    omega
  have cg95raw : 3*((-1)*a + (1)*o + (3)*g + (-6)*g1 + (-1)*wp + (-1)*m + (4)*zz + (2)*e2 + (-1)*th + (1)*k + (-1)*kr + (3)*loss + (6)*R + (2)*fw + (15)*x + (1)*Vv + (-1)*sc + (-4)*H + (11)*az) ≤ (-17:ℤ) := by linarith only [u10, u21, u19, u15, u8, u16, u11, u3, cg93, cg77, u20, u7, u14]
  have cg95 : (-1)*a + (1)*o + (3)*g + (-6)*g1 + (-1)*wp + (-1)*m + (4)*zz + (2)*e2 + (-1)*th + (1)*k + (-1)*kr + (3)*loss + (6)*R + (2)*fw + (15)*x + (1)*Vv + (-1)*sc + (-4)*H + (11)*az ≤ (-6:ℤ) := by
    clear * - cg95raw
    omega
  have cg96raw : 2*((-1)*a + (1)*o + (4)*g + (-21)*g1 + (-1)*zd + (-1)*wp + (-2)*m + (14)*zz + (2)*e2 + (-1)*th + (3)*k + (-1)*kr + (6)*loss + (21)*R + (1)*fw + (45)*x + (-1)*sc + (1)*chg + (-3)*H + (10)*az) ≤ (-41:ℤ) := by linarith only [u21, u19, u15, u16, u11, u3, u9, u6, cg93, u20, u18, u14]
  have cg96 : (-1)*a + (1)*o + (4)*g + (-21)*g1 + (-1)*zd + (-1)*wp + (-2)*m + (14)*zz + (2)*e2 + (-1)*th + (3)*k + (-1)*kr + (6)*loss + (21)*R + (1)*fw + (45)*x + (-1)*sc + (1)*chg + (-3)*H + (10)*az ≤ (-21:ℤ) := by
    clear * - cg96raw
    omega
  have cg97raw : 3*((-1)*a + (2)*o + (3)*g + (-4)*g1 + (-2)*m + (3)*zz + (2)*e2 + (-1)*th + (1)*k + (-3)*kr + (4)*loss + (5)*R + (3)*fw + (14)*x + (3)*Vv + (-1)*sc + (-3)*H + (6)*az) ≤ (-7:ℤ) := by linarith only [u19, cg95, u11, u8, u10, cg77, u14, u3, u20, u18, u22, u12, u13, u21, u15, u17]
  have cg97 : (-1)*a + (2)*o + (3)*g + (-4)*g1 + (-2)*m + (3)*zz + (2)*e2 + (-1)*th + (1)*k + (-3)*kr + (4)*loss + (5)*R + (3)*fw + (14)*x + (3)*Vv + (-1)*sc + (-3)*H + (6)*az ≤ (-3:ℤ) := by
    clear * - cg97raw
    omega
  have cg99raw : 27*((-1)*a + (2)*o + (3)*g + (-2)*g1 + (-1)*zd + (1)*wp + (-2)*m + (2)*zz + (-1)*th + (-2)*kr + (2)*loss + (3)*R + (9)*x + (1)*Vv + (-1)*sc + (-3)*H + (7)*az) ≤ (53:ℤ) := by linarith only [u18, u13, u8, u12, u19, u22, cg97, u20, u14, u17, u1, cg93, u10, u7, u16, u11, u15, u21]
  have cg99 : (-1)*a + (2)*o + (3)*g + (-2)*g1 + (-1)*zd + (1)*wp + (-2)*m + (2)*zz + (-1)*th + (-2)*kr + (2)*loss + (3)*R + (9)*x + (1)*Vv + (-1)*sc + (-3)*H + (7)*az ≤ (1:ℤ) := by
    clear * - cg99raw
    omega
  have cg100raw : 18*((-2)*a + (2)*o + (6)*g + (-24)*g1 + (-3)*zd + (-2)*wp + (-2)*m + (18)*zz + (4)*e2 + (-2)*th + (3)*k + (-2)*kr + (8)*loss + (23)*R + (4)*fw + (54)*x + (-1)*Vv + (-1)*sc + (-11)*H + (37)*az) ≤ (-445:ℤ) := by linarith only [u13, u8, u17, u11, u4, u20, u7, u22, cg94, u21, cg93, u14, u12, u10, u19, u18, u6, u16]
  have cg100 : (-2)*a + (2)*o + (6)*g + (-24)*g1 + (-3)*zd + (-2)*wp + (-2)*m + (18)*zz + (4)*e2 + (-2)*th + (3)*k + (-2)*kr + (8)*loss + (23)*R + (4)*fw + (54)*x + (-1)*Vv + (-1)*sc + (-11)*H + (37)*az ≤ (-25:ℤ) := by
    clear * - cg100raw
    omega
  have cg102raw : 4*((-1)*a + (-3)*sc) ≤ (33:ℤ) := by linarith only [u3, u22, u1]
  have cg102 : (-1)*a + (-3)*sc ≤ (8:ℤ) := by
    clear * - cg102raw
    omega
  have cg103raw : 17*((-2)*a + (2)*o + (6)*g + (-31)*g1 + (-4)*zd + (-3)*wp + (-2)*m + (22)*zz + (2)*e2 + (-2)*th + (4)*k + (-2)*kr + (9)*loss + (30)*R + (3)*fw + (66)*x + (-2)*Vv + (-1)*sc + (-14)*H + (50)*az) ≤ (-529:ℤ) := by linarith only [u12, u6, u16, u14, u10, cg100, cg94, u11, u22, u19, u4, u20, u8, u17, u18, u7, u21, u13]
  have cg103 : (-2)*a + (2)*o + (6)*g + (-31)*g1 + (-4)*zd + (-3)*wp + (-2)*m + (22)*zz + (2)*e2 + (-2)*th + (4)*k + (-2)*kr + (9)*loss + (30)*R + (3)*fw + (66)*x + (-2)*Vv + (-1)*sc + (-14)*H + (50)*az ≤ (-32:ℤ) := by
    clear * - cg103raw
    omega
  have cg104raw : 7*((-2)*a + (2)*o + (6)*g + (-31)*g1 + (-4)*zd + (-2)*wp + (-5)*m + (23)*zz + (1)*e2 + (-1)*th + (4)*k + (-2)*kr + (10)*loss + (32)*R + (1)*fw + (67)*x + (-3)*Vv + (-1)*sc + (-11)*H + (38)*az) ≤ (-200:ℤ) := by linarith only [u17, u10, u15, u11, u6, u13, u18, u16, u22, cg99, u4, cg94, u20, cg103, u12, u19, u14, cg96, u8]
  have cg104 : (-2)*a + (2)*o + (6)*g + (-31)*g1 + (-4)*zd + (-2)*wp + (-5)*m + (23)*zz + (1)*e2 + (-1)*th + (4)*k + (-2)*kr + (10)*loss + (32)*R + (1)*fw + (67)*x + (-3)*Vv + (-1)*sc + (-11)*H + (38)*az ≤ (-29:ℤ) := by
    clear * - cg104raw
    omega
  have cg106raw : 3*((-1)*a + (-2)*sc) ≤ (16:ℤ) := by linarith only [u3, cg102]
  have cg106 : (-1)*a + (-2)*sc ≤ (5:ℤ) := by
    clear * - cg106raw
    omega
  have cg108raw : 4*((-3)*a + (1)*o + (3)*g + (-16)*g1 + (-3)*zd + (-3)*m + (12)*zz + (1)*e2 + (1)*k + (5)*loss + (15)*R + (31)*x + (-3)*Vv + (-1)*sc + (-5)*H + (21)*az) ≤ (-41:ℤ) := by linarith only [u17, u12, u21, u11, u18, u13, u8, u3, cg104, u6, cg106]
  have cg108 : (-3)*a + (1)*o + (3)*g + (-16)*g1 + (-3)*zd + (-3)*m + (12)*zz + (1)*e2 + (1)*k + (5)*loss + (15)*R + (31)*x + (-3)*Vv + (-1)*sc + (-5)*H + (21)*az ≤ (-11:ℤ) := by
    clear * - cg108raw
    omega
  linarith only [cg106, cg108, cg99, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u3, u6, u7, u8]

private theorem transportLeaf155 {h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ chg) (u3 : 0 ≤ th - ep - h - 1) (u4 : 0 ≤ zd) (u5 : 2 * pb - (th - ep - h - 1) = 1) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : 6 * H ≤ 16 * az) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : Vv = kr - 2 * x) (u11 : fw = wp + (R - g1)) (u12 : g - 1 - R - pb ≤ P) (u13 : g1 = H) (u14 : k = 2 * kr) (u15 : loss = -(o + 2 * fw)) (u16 : loss ≤ 2 * m - th + 2) (u17 : o = 2 * e2 + zz) (u18 : sc = k + R - g1) (u19 : th = o + 2 * g) (u20 : wp = g + zd) (u21 : x = e2 + wp) (u22 : zz = 1) : False := by
  omega

private theorem transportLeaf156 {a h o g1 yd wp yy zz e2 k loss R fw x sc chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : -10 ≤ a + zz + 4 * sc) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g1 = H) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf157 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 2 * ep - 2 ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u8 : a + h = 2 * o + yy) (u9 : ep - 1 ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf158 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 2 * ep - 2 ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf159 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : -10 ≤ a + zz + 4 * sc) (u3 : 0 ≤ 2 * ep - m) (u4 : 0 ≤ chg) (u5 : 0 ≤ m) (u6 : 0 ≤ yd) (u7 : 16 ≤ H) (u8 : 2 * pb - (th - ep - h - 1) = 0) (u9 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u10 : P = e2 + 2 * wp) (u11 : a + h = 2 * o + yy) (u12 : fw = wp + (R - g1)) (u13 : g - 1 - R - pb ≤ P) (u14 : g1 = H) (u15 : loss = -(o + 2 * fw)) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf160 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : -10 ≤ a + zz + 4 * sc) (u3 : 0 ≤ 2 * ep - m) (u4 : 0 ≤ chg) (u5 : 0 ≤ m) (u6 : 0 ≤ yd) (u7 : 16 ≤ H) (u8 : 2 * pb - (th - ep - h - 1) = 1) (u9 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u10 : P = e2 + 2 * wp) (u11 : a + h = 2 * o + yy) (u12 : fw = wp + (R - g1)) (u13 : g - 1 - R - pb ≤ P) (u14 : g1 = H) (u15 : loss = -(o + 2 * fw)) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf161 {a h o g g1 yd zd wp yy zz e2 k loss R fw x sc chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : -10 ≤ a + zz + 4 * sc) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g + zd = g1 + yd) (u10 : g + zd ≤ wp) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf162 {a h o g g1 yd zd wp m yy zz e2 k loss R fw x sc ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : -10 ≤ a + zz + 4 * sc) (u3 : 0 ≤ 2 * ep - m) (u4 : 0 ≤ chg) (u5 : 0 ≤ m) (u6 : 0 ≤ yd) (u7 : 16 ≤ H) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u9 : a + h = 2 * o + yy) (u10 : ep - 1 ≤ a + 2 * R) (u11 : fw = wp + (R - g1)) (u12 : g + zd = g1 + yd) (u13 : g + zd ≤ wp) (u14 : g1 = H) (u15 : loss = -(o + 2 * fw)) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf163 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 0 ≤ zd) (u6 : 16 ≤ H) (u7 : 2 * ep - 2 ≤ k) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf164 {o g g1 zd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ g) (u3 : 0 ≤ m) (u4 : 0 ≤ zd) (u5 : 16 ≤ H) (u6 : 2 * H ≤ g1) (u7 : 2 * ep - 2 ≤ k) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2) (u13 : o = 2 * e2 + zz) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf165 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ a) (u4 : 0 ≤ g) (u5 : 0 ≤ zd) (u6 : 16 ≤ H) (u7 : 2 * H ≤ g1) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u9 : a + h = 2 * o + yy) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf166 {a o g g1 zd P wp m zz e2 th k kr loss R fw x sc pb chg H : ℤ} (u0 : -10 ≤ a + zz + 4 * sc) (u1 : 0 ≤ zd) (u2 : 2 * H ≤ g1) (u3 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u4 : P = e2 + 2 * wp) (u5 : fw = wp + (R - g1)) (u6 : g - 1 - R - pb ≤ P) (u7 : g1 - H ≤ chg) (u8 : k = 2 * kr) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th + 2) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : pb = 0) (u14 : sc = k + R - g1) (u15 : th - m - 1 - a = 2 * R) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  have cg32raw : 37*((-1)*o + (-1)*g + (-1)*P + (2)*wp + (-1)*m + (-1)*zz + (2)*e2 + (1)*th + (-1)*k + (1)*kr + (1)*loss + (1)*R + (-2)*sc + (-1)*pb) ≤ (237:ℤ) := by linarith only [u2, u19, u0, u16, u7, u18, u13, u4, u5, u15, u17, u12, u3, u10, u8, u6, u14, u9, u1]
  have cg32 : (-1)*o + (-1)*g + (-1)*P + (2)*wp + (-1)*m + (-1)*zz + (2)*e2 + (1)*th + (-1)*k + (1)*kr + (1)*loss + (1)*R + (-2)*sc + (-1)*pb ≤ (6:ℤ) := by
    clear * - cg32raw
    omega
  have cg33raw : 5*((-1)*o + (-2)*P + (3)*wp + (-2)*m + (-1)*zz + (2)*e2 + (1)*th + (-1)*kr + (1)*loss + (-1)*fw + (-1)*sc + (-1)*pb) ≤ (27:ℤ) := by linarith only [u5, u13, u14, cg32, u19, u9, u10, u4, u8, u11, u6]
  have cg33 : (-1)*o + (-2)*P + (3)*wp + (-2)*m + (-1)*zz + (2)*e2 + (1)*th + (-1)*kr + (1)*loss + (-1)*fw + (-1)*sc + (-1)*pb ≤ (5:ℤ) := by
    clear * - cg33raw
    omega
  have cg35raw : 3*((-1)*o + (-8)*g1 + (-1)*zd + (-1)*P + (1)*wp + (6)*zz + (2)*e2 + (-1)*th + (2)*k + (-1)*kr + (2)*loss + (8)*R + (17)*x + (-1)*sc) ≤ (-19:ℤ) := by linarith only [u17, u13, u12, u14, u2, cg33, u5, u19, u8, u7, u11, u6, u1, u3]
  have cg35 : (-1)*o + (-8)*g1 + (-1)*zd + (-1)*P + (1)*wp + (6)*zz + (2)*e2 + (-1)*th + (2)*k + (-1)*kr + (2)*loss + (8)*R + (17)*x + (-1)*sc ≤ (-7:ℤ) := by
    clear * - cg35raw
    omega
  linarith only [cg33, cg35, u1, u10, u11, u12, u13, u14, u16, u17, u18, u19, u4, u5, u8, u9]

private theorem transportLeaf167 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x sc ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ zd) (u4 : 2 * H ≤ g1) (u5 : 2 * pb - (th - ep - h - 1) = 0) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - 1 - R - pb ≤ P) (u10 : g1 - H ≤ chg) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g + zd) (u20 : x = e2 + wp) (u21 : zz = 1) : False := by
  have cg35raw : 4*((-1)*a + (-1)*h + (-1)*g + (-1)*wp + (-1)*zz + (-2)*e2 + (1)*th + (-2)*R + (-1)*sc + (-1)*ep + (-2)*pb) ≤ (19:ℤ) := by linarith only [u0, u17, u18, u14, u9, u1, u2, u7, u5, u15]
  have cg35 : (-1)*a + (-1)*h + (-1)*g + (-1)*wp + (-1)*zz + (-2)*e2 + (1)*th + (-2)*R + (-1)*sc + (-1)*ep + (-2)*pb ≤ (4:ℤ) := by
    clear * - cg35raw
    omega
  have cg38raw : 2*((-1)*a + (-1)*h + (-2)*m + (2)*th + (-1)*k + (1)*kr + (1)*loss + (-2)*R + (-1)*ep + (-2)*pb) ≤ (9:ℤ) := by linarith only [u11, u15, u16, u13, u17, u5, u18, u8, u12, cg35]
  have cg38 : (-1)*a + (-1)*h + (-2)*m + (2)*th + (-1)*k + (1)*kr + (1)*loss + (-2)*R + (-1)*ep + (-2)*pb ≤ (4:ℤ) := by
    clear * - cg38raw
    omega
  linarith only [cg38, u0, u10, u11, u12, u13, u14, u15, u17, u18, u19, u2, u20, u21, u3, u4, u5, u6, u7, u8, u9]

private theorem transportLeaf168 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x sc ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ zd) (u4 : 2 * H ≤ g1) (u5 : 2 * pb - (th - ep - h - 1) = 1) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - 1 - R - pb ≤ P) (u10 : g1 - H ≤ chg) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g + zd) (u20 : x = e2 + wp) (u21 : zz = 1) : False := by
  have cg35raw : 2*((1)*m + (-2)*th + (1)*pb) ≤ (1:ℤ) := by linarith only [u2, u5, u0, u14]
  have cg35 : (1)*m + (-2)*th + (1)*pb ≤ (0:ℤ) := by
    clear * - cg35raw
    omega
  have cg36raw : 6*((-1)*o + (-15)*g1 + (-1)*P + (-1)*wp + (1)*m + (8)*zz + (-2)*e2 + (-1)*th + (2)*k + (1)*kr + (2)*loss + (15)*R + (-2)*fw + (30)*x + (-3)*sc + (1)*chg + (1)*H) ≤ (-53:ℤ) := by linarith only [u8, u7, u11, u15, u20, u4, u17, u18, u3, u1, u16, u6, u12, cg35, u21, u19, u10, u13, u9]
  have cg36 : (-1)*o + (-15)*g1 + (-1)*P + (-1)*wp + (1)*m + (8)*zz + (-2)*e2 + (-1)*th + (2)*k + (1)*kr + (2)*loss + (15)*R + (-2)*fw + (30)*x + (-3)*sc + (1)*chg + (1)*H ≤ (-9:ℤ) := by
    clear * - cg36raw
    omega
  have cg37raw : 31*((-1)*a + (-2)*o + (-1)*g + (-5)*g1 + (-1)*zd + (-3)*wp + (3)*zz + (2)*k + (-1)*kr + (1)*loss + (4)*R + (11)*x + (-4)*sc) ≤ (117:ℤ) := by linarith only [u19, u20, u15, u10, u17, u16, u21, u1, u18, u7, u11, u12, u9, cg35, u13, cg36, u8, u3]
  have cg37 : (-1)*a + (-2)*o + (-1)*g + (-5)*g1 + (-1)*zd + (-3)*wp + (3)*zz + (2)*k + (-1)*kr + (1)*loss + (4)*R + (11)*x + (-4)*sc ≤ (3:ℤ) := by
    clear * - cg37raw
    omega
  have cg39raw : 14*((-1)*a + (2)*o + (2)*g + (-20)*g1 + (-1)*P + (2)*wp + (-1)*m + (11)*zz + (3)*k + (-1)*kr + (5)*loss + (18)*R + (1)*fw + (40)*x + (-1)*sc + (1)*chg + (1)*H) ≤ (-253:ℤ) := by linarith only [u9, u16, u19, u12, u11, u18, u21, u3, cg37, u7, u6, cg35, u17, u20, u8, u13, u4, u10, u15]
  have cg39 : (-1)*a + (2)*o + (2)*g + (-20)*g1 + (-1)*P + (2)*wp + (-1)*m + (11)*zz + (3)*k + (-1)*kr + (5)*loss + (18)*R + (1)*fw + (40)*x + (-1)*sc + (1)*chg + (1)*H ≤ (-19:ℤ) := by
    clear * - cg39raw
    omega
  have cg43raw : 4*((-1)*a + (1)*o + (2)*g + (-18)*g1 + (-1)*zd + (-2)*m + (10)*zz + (-1)*th + (3)*k + (5)*loss + (17)*R + (37)*x + (-2)*sc) ≤ (-61:ℤ) := by linarith only [u8, u10, u18, u20, u16, u19, u21, u11, u13, cg39, cg37, u14, u7, u12, u15]
  have cg43 : (-1)*a + (1)*o + (2)*g + (-18)*g1 + (-1)*zd + (-2)*m + (10)*zz + (-1)*th + (3)*k + (5)*loss + (17)*R + (37)*x + (-2)*sc ≤ (-16:ℤ) := by
    clear * - cg43raw
    omega
  linarith only [cg35, cg43, u1, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u3, u7, u8, u9]

private theorem transportLeaf169 {a h o g1 wp yy zz e2 k loss R fw x sc chg H : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ a) (u3 : 0 ≤ wp) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g1 - H ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : x = e2 + wp) (u15 : yy ≤ 1) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf170 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u8 : a + h = 2 * o + yy) (u9 : ep - 1 ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf171 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf172 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : 2 * pb - (th - ep - h - 1) = 0) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - 1 - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf173 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : 2 * pb - (th - ep - h - 1) = 1) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - 1 - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf174 {o g1 P wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ m) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2) (u13 : o = 2 * e2 + zz) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf175 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ zd) (u5 : 16 ≤ H) (u6 : 2 * H ≤ g1) (u7 : 2 * ep - 2 ≤ k) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : ep ≤ th - m) (u12 : fw = wp + (R - g1)) (u13 : g + zd ≤ wp) (u14 : g1 - H ≤ chg) (u15 : loss = -(o + 2 * fw)) (u16 : loss ≤ 2 * m - th + 2) (u17 : o = 2 * e2 + zz) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf176 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 16 ≤ H) (u6 : 2 * H ≤ g1) (u7 : 2 * ep - 2 ≤ k) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R)) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf177 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : -1 ≤ h) (u1 : -11 ≤ a + zz + 4 * sc) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ m) (u5 : 0 ≤ zd) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf178 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ zd) (u5 : 2 * ep - 2 ≤ k) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : ep - 1 ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th + 2) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf179 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ zd) (u5 : 2 * ep - 2 ≤ k) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th + 2) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - 1 - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf180 {a h o g1 wp yy zz e2 k loss R fw x sc chg : ℤ} (u0 : -1 ≤ h) (u1 : -11 ≤ a + zz + 4 * sc) (u2 : 0 ≤ a) (u3 : 0 ≤ chg) (u4 : 0 ≤ wp) (u5 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : x = e2 + wp) (u13 : yy ≤ 1) (u14 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf181 {a h o g1 wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ chg) (u4 : 0 ≤ wp) (u5 : 2 * ep - 2 ≤ k) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : ep - 1 ≤ a + 2 * R) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : o = 2 * e2 + zz) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf182 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ chg) (u4 : 0 ≤ g1) (u5 : 0 ≤ yd) (u6 : 2 * ep - 2 ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : pb = 0) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf183 {h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ P) (u4 : 0 ≤ chg) (u5 : 0 ≤ m) (u6 : 2 * ep - 2 ≤ k) (u7 : 2 * pb - (th - ep - h - 1) = 0) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf184 {a h o g g1 P wp m yy zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ chg) (u4 : 0 ≤ g) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 1) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf185 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : -1 ≤ h) (u1 : -11 ≤ a + zz + 4 * sc) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ m) (u5 : 0 ≤ zd) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g + zd ≤ wp) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf186 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ zd) (u5 : 2 * ep - 2 ≤ k) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : ep - 1 ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf187 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ chg) (u4 : 0 ≤ g) (u5 : 0 ≤ zd) (u6 : 2 * ep - 2 ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd ≤ wp) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf188 {o g1 P wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ chg) (u4 : 0 ≤ m) (u5 : 2 * ep - 2 ≤ k) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2) (u11 : o = 2 * e2 + zz) (u12 : x = e2 + wp) (u13 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf189 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 2 * ep - 2 ≤ k) (u4 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u5 : ep ≤ th - m) (u6 : fw = wp + (R - g1)) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th + 2) (u9 : m ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : th = o + 2 * g) (u12 : wp = g + zd) (u13 : x = e2 + wp) (u14 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf190 {a o g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az : ℤ} (u0 : -11 ≤ a + zz + 4 * sc) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ zd) (u4 : 16 * az ≤ 5 * H) (u5 : 16 ≤ H) (u6 : 2 * ep - 2 ≤ k) (u7 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u9 : Vv = kr - 2 * x) (u10 : fw = wp + (R - g1)) (u11 : g1 - H ≤ chg) (u12 : g1 = H) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th + 2) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th - m - 1 - a = 2 * R) (u19 : x = e2 + wp) (u20 : zz = 1) : False := by
  have cg32raw : 12*((-1)*a + (-7)*g1 + (-1)*zd + (-1)*m + (6)*zz + (1)*e2 + (1)*th + (2)*k + (-1)*kr + (2)*loss + (6)*R + (1)*fw + (11)*x + (-3)*Vv + (1)*ep + (-1)*H + (3)*az) ≤ (-113:ℤ) := by linarith only [u0, u18, u9, u12, u3, u7, u14, u20, u11, u13, u17, u5, u2, u10, u19, u15, u6, u8, u16, u1]
  have cg32 : (-1)*a + (-7)*g1 + (-1)*zd + (-1)*m + (6)*zz + (1)*e2 + (1)*th + (2)*k + (-1)*kr + (2)*loss + (6)*R + (1)*fw + (11)*x + (-3)*Vv + (1)*ep + (-1)*H + (3)*az ≤ (-10:ℤ) := by
    clear * - cg32raw
    omega
  linarith only [cg32, u0, u1, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u2, u20, u3, u4, u6, u7, u8, u9]

private theorem transportLeaf191 {o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc pb chg H az : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ zd) (u2 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u3 : 6 * H ≤ 16 * az) (u4 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u5 : P = e2 + 2 * wp) (u6 : Vv = kr - 2 * x) (u7 : fw = wp + (R - g1)) (u8 : g - 1 - R - pb ≤ P) (u9 : g1 = H) (u10 : k = 2 * kr) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th + 2) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : pb = 0) (u16 : sc = k + R - g1) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf192 {h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ chg) (u3 : 0 ≤ zd) (u4 : 2 * pb - (th - ep - h - 1) = 0) (u5 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u6 : 6 * H ≤ 16 * az) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : Vv = kr - 2 * x) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = H) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th + 2) (u16 : m ≤ 2 * th) (u17 : o = 2 * e2 + zz) (u18 : sc = k + R - g1) (u19 : th = o + 2 * g) (u20 : wp = g + zd) (u21 : x = e2 + wp) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf193 {a o g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az : ℤ} (u0 : -11 ≤ a + zz + 4 * sc) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ chg) (u4 : 0 ≤ zd) (u5 : 16 * az ≤ 5 * H) (u6 : 16 ≤ H) (u7 : 2 * ep - 2 ≤ k) (u8 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u9 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u10 : Vv = kr - 2 * x) (u11 : fw = wp + (R - g1)) (u12 : g1 = H) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th + 2) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th - m - 1 - a = 2 * R) (u19 : x = e2 + wp) (u20 : zz = 1) : False := by
  have cg32raw : 5*((-1)*a + (1)*wp + (-1)*zz + (1)*e2 + (-1)*kr + (1)*loss + (2)*R + (3)*x + (2)*Vv + (-4)*sc + (-1)*ep + (-6)*H + (14)*az) ≤ (27:ℤ) := by linarith only [u7, u18, u5, u12, u19, u14, u0, u10, u20, u1, u11, u8, u13, u16, u4, u2, u6, u15]
  have cg32 : (-1)*a + (1)*wp + (-1)*zz + (1)*e2 + (-1)*kr + (1)*loss + (2)*R + (3)*x + (2)*Vv + (-4)*sc + (-1)*ep + (-6)*H + (14)*az ≤ (5:ℤ) := by
    clear * - cg32raw
    omega
  have cg33raw : 133*((-1)*a + (-9)*g1 + (-1)*zd + (-1)*wp + (7)*zz + (1)*e2 + (1)*k + (3)*loss + (10)*R + (2)*fw + (19)*x + (-2)*Vv + (1)*ep + (-2)*H + (4)*az) ≤ (-3138:ℤ) := by linarith only [u18, u17, u20, u10, u11, u8, u19, u14, u2, u13, u16, u4, u7, u15, u6, cg32, u3, u12, u9, u1]
  have cg33 : (-1)*a + (-9)*g1 + (-1)*zd + (-1)*wp + (7)*zz + (1)*e2 + (1)*k + (3)*loss + (10)*R + (2)*fw + (19)*x + (-2)*Vv + (1)*ep + (-2)*H + (4)*az ≤ (-24:ℤ) := by
    clear * - cg33raw
    omega
  have cg34raw : 3*((-1)*a + (1)*g1 + (-1)*zd + (-1)*wp + (1)*zz + (1)*e2 + (1)*loss + (2)*fw + (-2)*x + (-2)*Vv + (-2)*H + (5)*az) ≤ (-14:ℤ) := by linarith only [u20, u10, u11, u8, u19, u14, u2, u13, u16, u4, u7, u6, cg32, u12]
  have cg34 : (-1)*a + (1)*g1 + (-1)*zd + (-1)*wp + (1)*zz + (1)*e2 + (1)*loss + (2)*fw + (-2)*x + (-2)*Vv + (-2)*H + (5)*az ≤ (-5:ℤ) := by
    clear * - cg34raw
    omega
  have cg35raw : 35*((-2)*a + (1)*o + (-7)*g1 + (-1)*zd + (-1)*wp + (-1)*m + (6)*zz + (1)*e2 + (1)*th + (1)*k + (-1)*kr + (4)*loss + (7)*R + (4)*fw + (17)*x + (-1)*sc + (1)*ep + (-5)*H + (11)*az) ≤ (-569:ℤ) := by linarith only [u16, u2, u4, u20, u11, u17, u15, u18, u12, cg33, u1, u10, u14, u5, u8, cg34, u7, u13]
  have cg35 : (-2)*a + (1)*o + (-7)*g1 + (-1)*zd + (-1)*wp + (-1)*m + (6)*zz + (1)*e2 + (1)*th + (1)*k + (-1)*kr + (4)*loss + (7)*R + (4)*fw + (17)*x + (-1)*sc + (1)*ep + (-5)*H + (11)*az ≤ (-17:ℤ) := by
    clear * - cg35raw
    omega
  have cg36raw : 45*((-2)*a + (2)*o + (-6)*g1 + (-1)*zd + (-2)*wp + (-1)*m + (4)*zz + (-1)*e2 + (1)*th + (1)*kr + (4)*loss + (6)*R + (5)*fw + (14)*x + (-2)*sc + (2)*ep + (-7)*H + (19)*az) ≤ (-496:ℤ) := by linarith only [u18, u11, u15, u20, cg35, u19, u12, u13, u1, u10, u16, u17, u8, u7, u2, u14, u0, u5, u4]
  have cg36 : (-2)*a + (2)*o + (-6)*g1 + (-1)*zd + (-2)*wp + (-1)*m + (4)*zz + (-1)*e2 + (1)*th + (1)*kr + (4)*loss + (6)*R + (5)*fw + (14)*x + (-2)*sc + (2)*ep + (-7)*H + (19)*az ≤ (-12:ℤ) := by
    clear * - cg36raw
    omega
  have cg38raw : 23*((-1)*a + (1)*o + (-7)*g1 + (-1)*zd + (-1)*wp + (-1)*m + (4)*zz + (-2)*e2 + (1)*th + (-1)*k + (3)*kr + (3)*loss + (8)*R + (1)*fw + (16)*x + (1)*Vv + (-2)*sc + (1)*ep + (-5)*H + (11)*az) ≤ (-211:ℤ) := by linarith only [u0, u11, u7, u10, u1, u16, u8, u4, u3, u19, u20, u12, u14, u17, u18, u13, u15, u2, cg36, u9]
  have cg38 : (-1)*a + (1)*o + (-7)*g1 + (-1)*zd + (-1)*wp + (-1)*m + (4)*zz + (-2)*e2 + (1)*th + (-1)*k + (3)*kr + (3)*loss + (8)*R + (1)*fw + (16)*x + (1)*Vv + (-2)*sc + (1)*ep + (-5)*H + (11)*az ≤ (-10:ℤ) := by
    clear * - cg38raw
    omega
  have cg39raw : 25*((2)*o + (1)*g1 + (-1)*zd + (-2)*wp + (-3)*e2 + (-1)*k + (-1)*kr + (2)*loss + (1)*R + (3)*fw + (4)*x + (1)*Vv + (-1)*sc + (-1)*H + (2)*az) ≤ (141:ℤ) := by linarith only [u8, u20, u14, u16, u7, u12, u19, u11, u10, cg38, u4, u1, u17, u18, u5, u13, u2, u0, u15]
  have cg39 : (2)*o + (1)*g1 + (-1)*zd + (-2)*wp + (-3)*e2 + (-1)*k + (-1)*kr + (2)*loss + (1)*R + (3)*fw + (4)*x + (1)*Vv + (-1)*sc + (-1)*H + (2)*az ≤ (5:ℤ) := by
    clear * - cg39raw
    omega
  linarith only [cg38, cg39, u1, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u2, u20, u3, u4, u5, u7, u8, u9]

private theorem transportLeaf194 {h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ chg) (u3 : 0 ≤ zd) (u4 : 2 * pb - (th - ep - h - 1) = 1) (u5 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u6 : 6 * H ≤ 16 * az) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : Vv = kr - 2 * x) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = H) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th + 2) (u16 : m ≤ 2 * th) (u17 : o = 2 * e2 + zz) (u18 : sc = k + R - g1) (u19 : th = o + 2 * g) (u20 : wp = g + zd) (u21 : x = e2 + wp) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf195 {a h o g1 yd wp m yy zz e2 k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ chg) (u4 : 0 ≤ m) (u5 : 0 ≤ yd) (u6 : 16 ≤ H) (u7 : 2 * ep - 2 ≤ k) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2) (u14 : o = 2 * e2 + zz) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf196 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 2 * ep - 2 ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u8 : a + h = 2 * o + yy) (u9 : ep - 1 ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf197 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 2 * ep - 2 ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf198 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 2 * ep - 2 ≤ k) (u7 : 2 * pb - (th - ep - h - 1) = 0) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - 1 - R - pb ≤ P) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf199 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 16 ≤ H) (u6 : 2 * ep - 2 ≤ k) (u7 : 2 * pb - (th - ep - h - 1) = 1) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - 1 - R - pb ≤ P) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf200 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ chg) (u4 : 0 ≤ zd) (u5 : 2 * ep - 2 ≤ k) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th + 2) (u13 : o = 2 * e2 + zz) (u14 : th = o + 2 * g) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf201 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 0 ≤ zd) (u6 : 16 ≤ H) (u7 : 2 * ep - 2 ≤ k) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf202 {a h o g1 P wp m yy zz e2 k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ m) (u5 : 16 ≤ H) (u6 : 2 * H ≤ g1) (u7 : 2 * ep - 2 ≤ k) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2) (u15 : o = 2 * e2 + zz) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf203 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ g) (u3 : 0 ≤ zd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep - 2 ≤ k) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : ep - 1 ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th + 2) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf204 {o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 2 * H ≤ g1) (u3 : 2 * ep - 2 ≤ k) (u4 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u5 : P = e2 + 2 * wp) (u6 : fw = wp + (R - g1)) (u7 : g - 1 - R - pb ≤ P) (u8 : g1 - H ≤ chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th + 2) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : pb = 0) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf205 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ zd) (u3 : 2 * H ≤ g1) (u4 : 2 * ep - 2 ≤ k) (u5 : 2 * pb - (th - ep - h - 1) = 0) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - 1 - R - pb ≤ P) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th + 2) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf206 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ zd) (u3 : 2 * H ≤ g1) (u4 : 2 * ep - 2 ≤ k) (u5 : 2 * pb - (th - ep - h - 1) = 1) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - 1 - R - pb ≤ P) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th + 2) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf207 {o g1 yd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ m) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u8 : fw = wp + (R - g1)) (u9 : g1 - H ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2) (u12 : o = 2 * e2 + zz) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf208 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u8 : a + h = 2 * o + yy) (u9 : ep - 1 ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf209 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf210 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : 2 * pb - (th - ep - h - 1) = 0) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - 1 - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf211 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : 2 * pb - (th - ep - h - 1) = 1) (u8 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - 1 - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf212 {a h o g1 P wp yy zz e2 k loss R fw x sc chg H : ℤ} (u0 : -1 ≤ h) (u1 : -11 ≤ a + zz + 4 * sc) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf213 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ g) (u3 : 0 ≤ zd) (u4 : 16 ≤ H) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 - H ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf214 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc chg H : ℤ} (u0 : -1 ≤ h) (u1 : -11 ≤ a + zz + 4 * sc) (u2 : 0 ≤ a) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 16 ≤ H) (u6 : 2 * H ≤ g1) (u7 : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R)) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem lossIX16416_exterior_int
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
    24 * (g1 - R) ≤ 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) := by
  by_contra! bad
  have badI : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R) := by clear * - bad; omega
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
        · exact transportLeaf2 hep0 hchg hg hh hzd hdl badI hff hpeq hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf3 hep0 hchg hm ho hwp hdl badI hpeq hloss hsc0x1 hsf hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf4 hep0 hchg hh ho hwp hdl badI hff hpe0x1 hpe0x0 hpeq hg1c0x0 hloss hsc1x1 hsf hDeq hyy1 hg1c0x1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf5 hep0 hchg ho hwp hdl badI hcf hpeq hmp hg1c0x0 hloss hsc1x1 hmcap hsf hpb0x1 hwr hDeq hg1c0x1
          · exact transportLeaf6 hep0 ha hchg hh hdl hpb1x1 badI hcf hpeq hmp hg1c0x0 hloss hsc1x1 hsf hpe1x0 hwr hDeq hg1c0x1
          · exact transportLeaf7 hep0 hchg hg hh ho hyd hdl hpb2x1 badI hcf hff hpeq hmp hg1c0x0 hloss hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf8 hep0 hP hchg hm ho hdl badI hcf hpeq hloss hsc0x1 hsf hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf9 hep0 hP hchg hh ho hdl badI hcf hff hpe0x1 hpe0x0 hpeq hg1c0x0 hloss hsc1x1 hsf hDeq hyy1 hg1c0x1
        · exact transportLeaf10 hep0 hchg hg hh hzd hdl badI hff hpeq hcr2x1 hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf11 hep0 hchg hm hzd hdl hsc0x0 badI hpeq hloss hsc0x1 hsf hwr hcr0x0 hDeq hg1c1x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf12 hep0 hchg hzd hdl badI hpe0x0 hpeq hloss hsc1x1 hsf hwr hsc1x0 hcr0x0 hDeq hg1c1x1
        · exact transportLeaf13 hep0 hchg hg hh hzd hdl hratio badI hVeq hff hpeq hg1c1x0 hdeq hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c1x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf14 hep0 hP hchg hm ho hdl badI hcf hpeq hloss hsc0x1 hsf hDeq hg1c1x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf15 hep0 hchg hh ho hyd hdl badI hff hpe0x1 hpe0x0 hpeq hg1c1x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c1x1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf16 hep0 hP hchg hg hm ho hdl badI hcf hpeq hmp hg1c1x0 hloss hsf hpb0x1 hDeq hg1c1x1
          · exact transportLeaf17 hep0 hP hchg hh hm ho hdl hpb1x1 badI hcf hpeq hmp hg1c1x0 hloss hsf hwr hDeq hg1c1x1
          · exact transportLeaf18 hep0 hP hchg hh hpb2x0 hdl hpb2x1 badI hcf hff hpeq hmp hg1c1x0 hloss hsf hpe1x0 hwr hsc1x0 hDeq hyy1 hg1c1x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf19 hep0 hchg hm hzd hdl hsc0x0 badI hpeq hcr2x1 hloss hsc0x1 hsf hwr hDeq hg1c1x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf20 hep0 hchg hzd hdl badI hpe0x0 hpeq hcr2x1 hloss hsc1x1 hsf hwr hsc1x0 hDeq hg1c1x1
        · exact transportLeaf21 hep0 hchg hg hh hzd hdl hratio badI hVeq hff hpeq hcr2x1 hg1c1x0 hdeq hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c1x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf0 hep0 hchg hg hm ho hzd hdl badI hpeq hloss hsc0x1 hsf hcr0x0 hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf22 hep0 hchg hg ho hzd hdl badI hpe0x0 hpeq hloss hsc1x1 hsf hwr hcr0x0 hDeq hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf23 hep0 ha hchg hzd hrg0x0 hH hdl hratio badI hVeq hpeq hg1c2x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
            · exact transportLeaf24 ha hchg hratio hrg1x0 badI hcf hVeq hpeq hmp hg1c2x0 hdeq hloss hsc1x1 hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x1 hg1c2x2
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf23 hep0 ha hchg hzd hrg0x0 hH hdl hratio badI hVeq hpeq hg1c2x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
            · exact transportLeaf25 hep0 hchg hh hzd hpb1x1 hratio hrg1x0 badI hcf hVeq hpeq hmp hg1c2x0 hdeq hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c2x2
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf23 hep0 ha hchg hzd hrg0x0 hH hdl hratio badI hVeq hpeq hg1c2x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
            · exact transportLeaf26 hep0 ha hchg hh hpb2x1 hratio hrg1x0 badI hcf hVeq hpeq hmp hg1c2x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x1 hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf27 hep0 hchg hm ho hyd hH hdl badI hpeq hg1c2x0 hloss hsc0x1 hsf hcr1x0 hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf28 hep0 hchg hh ho hyd hH hdl badI hff hpe0x1 hpe0x0 hpeq hg1c2x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf29 hep0 hchg hh ho hyd hH hdl badI hcf hff hpeq hmp hg1c2x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf30 hep0 hchg hh ho hyd hH hdl hpb1x1 badI hcf hff hpeq hmp hg1c2x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf31 hep0 hchg hh ho hyd hH hdl hpb2x1 badI hcf hff hpeq hmp hg1c2x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf8 hep0 hP hchg hm ho hdl badI hcf hpeq hloss hsc0x1 hsf hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf32 hep0 hchg hg ho hzd hdl badI hpe0x0 hpeq hcr2x1 hloss hsc1x1 hsf hwr hDeq hg1c2x2
        · exact transportLeaf33 hep0 hchg hh ho hyd hzd hH hdl badI hff hpeq hcr2x0 hcr2x1 hg1c2x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c2x2
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf34 hep0 hg hm ho hzd hH hg1c3x0 hdl badI hpeq hchgLo hloss hsc0x1 hsf hcr0x0 hDeq hg1c3x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf35 hep0 hg ho hzd hH hg1c3x0 hdl badI hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hwr hcr0x0 hDeq hg1c3x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf36 hep0 hzd hg1c3x0 hdl badI hcf hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hpb0x1 hwr hcr0x0 hDeq hg1c3x2
          · exact transportLeaf37 hep0 hh hzd hg1c3x0 hdl hpb1x1 badI hcf hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c3x2
          · exact transportLeaf38 hep0 hh hzd hg1c3x0 hdl hpb2x1 badI hcf hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c3x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf39 hep0 hm ho hyd hH hg1c3x0 hdl badI hpeq hchgLo hloss hsc0x1 hsf hcr1x0 hDeq hg1c3x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf40 hep0 hh ho hyd hH hg1c3x0 hdl badI hff hpe0x1 hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c3x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf41 hep0 hh ho hyd hH hg1c3x0 hdl badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c3x2
          · exact transportLeaf42 hep0 hh ho hyd hH hg1c3x0 hdl hpb1x1 badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c3x2
          · exact transportLeaf43 hep0 hh ho hyd hH hg1c3x0 hdl hpb2x1 badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c3x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf44 hep0 hP hm ho hH hg1c3x0 hdl badI hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c3x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf45 hep0 hP hh ho hg1c3x0 hdl badI hcf hff hpe0x1 hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hDeq hyy1 hg1c3x2
        · exact transportLeaf46 hep0 hh ho hyd hzd hH hg1c3x0 hdl badI hff hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c3x2

private theorem lossIX16416_high_int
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
    24 * (g1 - R) ≤ 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) := by
  by_contra! bad
  have badI : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf47 hres hchg hg ho hzd badI ha hpeq hloss hsc0x1 hsf hSeq hcr0x0 hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf1 hep0 hchg hg hh ho hzd hdl badI hff hpe0x1 hpe0x0 hpeq hg1c0x0 hloss hsc1x1 hsf hcr0x0 hDeq hyy1 hg1c0x1
        · exact transportLeaf48 hep0 hchg hzd hdl badI ha hpeq hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf49 hep0 hchg hg1_0 hm ho hyd hdl badI hpeq hloss hsc0x1 hsf hcr1x0 hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf50 hep0 hchg hg1_0 hh ho hyd hdl badI hff hpe0x1 hpe0x0 hpeq hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c0x1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf51 hep0 hchg hg1_0 ho hyd hdl badI hcf ha hpeq hmp hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hg1c0x1
          · exact transportLeaf52 hep0 hchg hg1_0 hh ho hyd hdl hpb1x1 badI hcf hpeq hmp hloss hsc1x1 hmcap hsf hwr hcr1x0 hDeq hg1c0x1
          · exact transportLeaf53 hep0 hchg hg1_0 hh ho hyd hdl hpb2x1 badI hcf ha hpeq hmp hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf54 hP hres hchg hh ho badI hcf hff hpeq hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf55 hep0 hchg hzd hdl badI hpe0x0 hpeq hcr2x1 hloss hsc1x1 hmcap hsf hwr hDeq hg1c0x1
        · exact transportLeaf56 hep0 hchg hzd hdl badI ha hpeq hcr2x1 hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf11 hep0 hchg hm hzd hdl hsc0x0 badI hpeq hloss hsc0x1 hsf hwr hcr0x0 hDeq hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf12 hep0 hchg hzd hdl badI hpe0x0 hpeq hloss hsc1x1 hsf hwr hsc1x0 hcr0x0 hDeq hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf57 hep0 hchg hzd hrg0x0 hH hdl hratio badI hVeq ha hpeq hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
            · exact transportLeaf58 hchg hratio hrg1x0 badI hcf hVeq ha hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x1 hg1c1x2
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf57 hep0 hchg hzd hrg0x0 hH hdl hratio badI hVeq ha hpeq hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
            · exact transportLeaf59 hep0 hh ho hyy0 hpb1x1 hratio hrg1x0 badI hcf hVeq hff hpeq hmp hchgLo hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x1 hg1c1x2
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf60 hep0 hchg hg ho hzd hrg0x0 hdl hratio badI hVeq ha hpeq hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
            · exact transportLeaf61 hep0 hchg hh hpb2x0 hzd hratio hrg1x0 badI hVeq ha hpeq hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf62 hep0 hm ho hyd hH hdl badI hpeq hchgLo hg1c1x0 hloss hsc0x1 hsf hcr1x0 hDeq hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf63 hep0 hh ho hyd hH hdl badI hff hpe0x1 hpe0x0 hpeq hchgLo hg1c1x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf64 hep0 hh ho hyd hH hdl badI hcf hff hpeq hmp hchgLo hg1c1x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf65 hep0 hh ho hyd hH hdl hpb1x1 badI hcf hff hpeq hmp hchgLo hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf66 hep0 hh ho hyd hH hdl hpb2x1 badI hcf hff hpeq hmp hchgLo hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf67 hep0 hm ho hyd hH hdl badI hpeq hcr2x0 hcr2x1 hchgLo hg1c1x0 hloss hsc0x1 hsf hDeq hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf68 hep0 hchg ho hyd hzd hH hdl badI hpe0x0 hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hsc1x1 hsf hwr hDeq hg1c1x2
        · exact transportLeaf69 hep0 ho hyd hzd hH hdl badI ha hpeq hcr2x0 hcr2x1 hchgLo hg1c1x0 hloss hmcap hsf hpe1x0 hwr hDeq hg1c1x2
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf70 hep0 hP hm ho hH hg1c2x0 hdl badI hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf71 hep0 hP ho hzd hH hg1c2x0 hdl badI hcf hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hwr hcr0x0 hDeq hg1c2x2
        · exact transportLeaf72 hep0 hzd hg1c2x0 hdl badI ha hpeq hchgLo hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf73 hep0 hm ho hyd hH hg1c2x0 hdl badI hpeq hchgLo hloss hsc0x1 hsf hcr1x0 hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf74 hep0 hh ho hyd hH hg1c2x0 hdl badI hff hpe0x1 hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf75 hep0 hh ho hyd hH hg1c2x0 hdl badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf76 hep0 hh ho hyd hH hg1c2x0 hdl hpb1x1 badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf77 hep0 hh ho hyd hH hg1c2x0 hdl hpb2x1 badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf70 hep0 hP hm ho hH hg1c2x0 hdl badI hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf78 hep0 hg ho hzd hH hg1c2x0 hdl badI hpe0x0 hpeq hcr2x1 hchgLo hloss hsc1x1 hsf hwr hDeq hg1c2x2
        · exact transportLeaf79 hep0 ho hyd hzd hH hg1c2x0 hdl badI ha hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hpe1x0 hwr hDeq hg1c2x2

private theorem lossIX16416_exception_int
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
    24 * (g1 - R) ≤ 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) := by
  by_contra! bad
  have badI : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R) := by clear * - bad; omega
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
        · exact transportLeaf2 hep0 hchg hg hh hzd hdl badI hff hpeq hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf49 hep0 hchg hg1_0 hm ho hyd hdl badI hpeq hloss hsc0x1 hsf hcr1x0 hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf80 hep0 hchg hg1_0 hh hyd ha hdl badI hff hpe0x1 hpe0x0 hpeq hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c0x1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf81 hep0 hchg hg ho ha hdl badI hcf hpeq hmp hg1c0x0 hloss hsc1x1 hsf hpb0x1 hpe1x0 hwr hDeq hg1c0x1
          · exact transportLeaf82 hep0 hchg hh ha hdl hpb1x1 badI hcf hpeq hmp hg1c0x0 hloss hsc1x1 hsf hpe1x0 hwr hDeq hg1c0x1
          · exact transportLeaf83 hep0 hchg hh ha hdl hpb2x1 badI hcf hpeq hmp hg1c0x0 hloss hsc1x1 hsf hpe1x0 hwr hDeq hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf8 hep0 hP hchg hm ho hdl badI hcf hpeq hloss hsc0x1 hsf hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf84 hep0 hP hchg hh ha hdl badI hcf hff hpe0x1 hpe0x0 hpeq hg1c0x0 hloss hsc1x1 hsf hDeq hyy1 hg1c0x1
        · exact transportLeaf85 hep0 hchg hg1_0 hh hm hyd hzd hdl badI hff hpeq hcr2x0 hcr2x1 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf86 hep0 hP hchg hh hm ha hdl badI hcf hff hpeq hloss hsc0x1 hsf hDeq hyy1 hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf12 hep0 hchg hzd hdl badI hpe0x0 hpeq hloss hsc1x1 hsf hwr hsc1x0 hcr0x0 hDeq hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf87 hep0 hchg hzd ha hrg0x0 hH hdl hratio badI hVeq hpeq hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
            · exact transportLeaf88 hchg ha hratio hrg1x0 badI hcf hVeq hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x1 hg1c1x2
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf87 hep0 hchg hzd ha hrg0x0 hH hdl hratio badI hVeq hpeq hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
            · exact transportLeaf89 hep0 hchg hh ha hpb1x1 hratio hrg1x0 badI hcf hVeq hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x1 hg1c1x2
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf87 hep0 hchg hzd ha hrg0x0 hH hdl hratio badI hVeq hpeq hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
            · exact transportLeaf90 hep0 hchg hh ha hpb2x1 hratio hrg1x0 badI hcf hVeq hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x1 hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf91 hep0 hchg hh hm hyd ha hH hdl badI hff hpeq hg1c1x0 hloss hsc0x1 hsf hcr1x0 hDeq hyy1 hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf92 hep0 hchg hh ho hyd hH hdl badI hff hpe0x1 hpe0x0 hpeq hg1c1x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf93 hep0 hchg hh ho hyd hH hdl badI hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf94 hep0 hchg hh ho hyd hH hdl hpb1x1 badI hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf95 hep0 hchg hh ho hyd hH hdl hpb2x1 badI hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf96 hep0 hchg hm ho hyd hH hdl badI hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hsc0x1 hsf hDeq hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf68 hep0 hchg ho hyd hzd hH hdl badI hpe0x0 hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hsc1x1 hsf hwr hDeq hg1c1x2
        · exact transportLeaf97 hep0 hchg hh ho hyd hzd hH hdl badI hff hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c1x2
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf98 hep0 hg hm ho hzd hH hg1c2x0 hdl badI hpeq hchgLo hloss hsc0x1 hsf hcr0x0 hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf99 hep0 hg hh hzd ha hH hg1c2x0 hdl badI hff hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hwr hcr0x0 hDeq hyy1 hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf100 hep0 ha hg1c2x0 hdl badI hcf hpeq hmp hchgLo hloss hsc1x1 hsf hpb0x1 hpe1x0 hwr hcr0x0 hDeq hg1c2x1 hg1c2x2
          · exact transportLeaf101 hep0 hh ha hg1c2x0 hdl hpb1x1 badI hcf hpeq hmp hchgLo hloss hsc1x1 hsf hpe1x0 hwr hDeq hg1c2x2
          · exact transportLeaf102 hep0 hh ha hg1c2x0 hdl hpb2x1 badI hcf hpeq hmp hchgLo hloss hsc1x1 hsf hpe1x0 hwr hcr0x0 hDeq hg1c2x1 hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf70 hep0 hP hm ho hH hg1c2x0 hdl badI hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf74 hep0 hh ho hyd hH hg1c2x0 hdl badI hff hpe0x1 hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf75 hep0 hh ho hyd hH hg1c2x0 hdl badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf76 hep0 hh ho hyd hH hg1c2x0 hdl hpb1x1 badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf77 hep0 hh ho hyd hH hg1c2x0 hdl hpb2x1 badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf70 hep0 hP hm ho hH hg1c2x0 hdl badI hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf78 hep0 hg ho hzd hH hg1c2x0 hdl badI hpe0x0 hpeq hcr2x1 hchgLo hloss hsc1x1 hsf hwr hDeq hg1c2x2
        · exact transportLeaf103 hep0 hh ho hyd hzd hH hg1c2x0 hdl badI hff hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c2x2

private theorem lossIX16416_three_int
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
    24 * (g1 - R) ≤ 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) := by
  by_contra! bad
  have badI : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (-38) + 1 ≤ 24 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf104 hchg hm hzd hres badI ha hpeq hloss hsc0x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf105 hep0 hchg hzd hdl badI hpe0x0 hpeq hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c0x1
        · exact transportLeaf106 hchg hm hzd hres badI ha hpeq hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf107 hchg hg1_0 hyd hres hh badI hff ha hpeq hloss hsc0x1 hsf hSeq hcr1x0 hDeq hyy1 hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf108 hep0 hchg hm hyd hres hh badI hff ha hpe0x1 hpeq hg1c0x0 hloss hsf hSeq hcr1x0 hDeq hyy1 hg1c0x1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf109 hchg hres badI hcf ha hpeq hmp hg1c0x0 hloss hmcap hsf hpb0x1 hSeq hpe1x0 hwr hsc1x0 hDeq
          · exact transportLeaf110 hep0 hchg hres hpb1x1 hh badI hcf ha hpeq hmp hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hsc1x0 hDeq
          · exact transportLeaf111 hep0 hchg hyd hdl hpb2x1 hh badI hcf hff ha hpeq hmp hg1c0x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf112 hchg hg hm hzd hres hh badI hff hpeq hcr2x1 hloss hsc0x1 hmcap hsf hSeq hwr hDeq hyy1 hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf113 hep0 hchg hwp hzd hres hh badI hff hpe0x1 hpeq hcr2x1 hg1c0x0 hloss hmcap hsf hSeq hwr hsc1x0 hDeq hyy1 hg1c0x1
        · exact transportLeaf114 hchg hwp hzd hres hh badI hff hpeq hcr2x1 hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hsc1x0 hDeq hyy1 hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf115 hchg hm hzd hres badI ha hpeq hloss hsc0x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf116 hep0 hchg hg hzd hres hh badI hff hpe0x0 hpeq hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf117 hchg hzd hrg0x0 hres hratio badI hVeq ha hpeq hg1c1x0 hdeq hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
            · exact transportLeaf118 hchg hzd hratio hrg1x0 badI hVeq ha hpeq hg1c1x0 hdeq hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf119 hchg hg ho hzd hrg0x0 hres hratio badI hVeq ha hpeq hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
            · exact transportLeaf120 hep0 hchg hzd hpb1x1 hh hratio hrg1x0 badI hcf hVeq hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c1x2
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf119 hchg hg ho hzd hrg0x0 hres hratio badI hVeq ha hpeq hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
            · exact transportLeaf118 hchg hzd hratio hrg1x0 badI hVeq ha hpeq hg1c1x0 hdeq hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf121 hchg ho hyd hH hres hh badI hff hpeq hg1c1x0 hloss hsc0x1 hsf hSeq hcr1x0 hDeq hyy1 hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf122 hep0 hchg ho hyd hH hdl hh badI hff hpe0x1 hpe0x0 hpeq hg1c1x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf123 hep0 hchg ho hyd hH hdl hh badI hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf124 hep0 hchg ho hyd hH hdl hpb1x1 hh badI hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf125 hep0 hchg ho hyd hH hdl hpb2x1 hh badI hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf126 hchg ho hyd hH hres hh badI hff hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf127 hep0 hchg hg hzd hres hh badI hff hpe0x0 hpeq hcr2x1 hloss hsc1x1 hmcap hsf hSeq hwr hDeq hyy1 hg1c1x2
        · exact transportLeaf128 hep0 hchg hyd hzd hH hdl hh badI hff ha hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c1x2
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf129 hP ho hH hres hg1c2x0 hh badI hcf hff hpeq hchgLo hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf130 hep0 hg hzd hH hres hg1c2x0 hh badI hff hpe0x0 hpeq hchgLo hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c2x2
        · exact transportLeaf131 hzd hres hg1c2x0 badI ha hpeq hchgLo hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf129 hP ho hH hres hg1c2x0 hh badI hcf hff hpeq hchgLo hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf132 hep0 ho hyd hH hg1c2x0 hdl hh badI hff hpe0x1 hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf133 hep0 ho hyd hH hg1c2x0 hdl hh badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf134 hep0 ho hyd hH hg1c2x0 hdl hpb1x1 hh badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf135 hep0 ho hyd hH hg1c2x0 hdl hpb2x1 hh badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf129 hP ho hH hres hg1c2x0 hh badI hcf hff hpeq hchgLo hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf136 hep0 hP ho hzd hH hres hg1c2x0 hh badI hcf hff hpe0x0 hpeq hcr2x1 hchgLo hloss hsc1x1 hsf hSeq hwr hDeq hyy1 hg1c2x2
        · exact transportLeaf137 hyd hzd hH hres hg1c2x0 hh badI hff ha hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c2x2

private theorem lossIX16416_one_int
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
    24 * (g1 - R) ≤ 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) := by
  by_contra! bad
  have badI : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (25) + 1 ≤ 24 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf138 hh hres hchg hg hm hzd badI hff hpeq hloss hsc0x1 hmcap hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf139 hep0 hchg hzd hdl badI hpe0x0 hpeq hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c0x1
        · exact transportLeaf140 hh hep0 hchg hwp hzd hdl badI hff hpeq hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf141 hh hep0 hP ha hchg hm hdl badI hcf hff hpeq hloss hsc0x1 hsf hDeq hyy1 hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf142 hh hres hep0 hP hchg hg hyd badI hcf hff hpe0x1 hpeq hg1c0x0 hloss hsf hSeq hwr hsc1x0 hcr1x0 hDeq hyy1 hg1c0x1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf143 hres ha hchg badI hcf hpeq hmp hg1c0x0 hloss hsc1x1 hmcap hsf hpb0x1 hSeq hpe1x0 hwr hDeq hg1c0x1
          · exact transportLeaf144 hh ho hep0 hP hchg hm hdl hpb1x1 badI hcf hpeq hmp hg1c0x0 hloss hsf hwr hDeq hg1c0x1
          · exact transportLeaf145 hh hres hep0 hP hchg hdl hpb2x1 badI hcf hff hpeq hmp hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf146 hh hres hP hchg hm hzd badI hcf hff hpeq hcr2x1 hloss hsc0x1 hmcap hsf hSeq hwr hDeq hyy1 hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf147 hh hep0 hchg hg hzd hdl badI hff hpe0x1 hpeq hcr2x1 hg1c0x0 hloss hsc1x1 hmcap hsf hwr hDeq hyy1 hg1c0x1
        · exact transportLeaf148 hh hres hP hchg hg hzd badI hcf hff hpeq hcr2x1 hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf149 hep0 hchg hm hzd hdl hsc0x0 badI hpeq hloss hsc0x1 hsf hwr hcr0x0 hDeq hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf150 hep0 hchg hzd hdl badI hpe0x0 hpeq hloss hsc1x1 hsf hwr hsc1x0 hcr0x0 hDeq hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf151 hres ha hchg hzd hrg0x0 hH hratio badI hVeq hpeq hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
            · exact transportLeaf152 hchg hzd hratio hrg1x0 badI hcf hVeq hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hmcap hsf hpb0x1 hSeq hwr hcr0x0 hDeq hg1c1x2
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf151 hres ha hchg hzd hrg0x0 hH hratio badI hVeq hpeq hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
            · exact transportLeaf153 hh hep0 hchg hzd hpb1x1 hratio hrg1x0 badI hcf hVeq hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c1x2
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf154 hh hres hep0 ha hchg hpb2x0 hzd hrg0x0 hratio badI hVeq hpeq hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
            · exact transportLeaf155 hh hep0 hchg hpb2x0 hzd hpb2x1 hratio hrg1x0 badI hcf hVeq hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hwr hcr0x0 hDeq hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf156 hh ho hres hchg hyd hH badI hff hpeq hg1c1x0 hloss hsc0x1 hsf hSeq hcr1x0 hDeq hyy1 hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf157 hh ho hep0 hchg hyd hH hdl badI hff hpe0x1 hpe0x0 hpeq hg1c1x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf158 hh ho hep0 hchg hyd hH hdl badI hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf159 hh ho hres hep0 hchg hm hyd hH hpb1x1 badI hcf hff hpeq hmp hg1c1x0 hloss hsf hSeq hwr hcr1x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf160 hh ho hres hep0 hchg hm hyd hH hpb2x1 badI hcf hff hpeq hmp hg1c1x0 hloss hsf hSeq hwr hcr1x0 hDeq hyy1 hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf161 hh ho hres hchg hyd hH badI hff hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf162 hh ho hres hep0 hchg hm hyd hH badI hff hpe0x1 hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hsf hSeq hDeq hyy1 hg1c1x2
        · exact transportLeaf163 hh hep0 ha hchg hyd hzd hH hdl badI hff hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c1x2
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf164 ho hep0 hg hm hzd hH hg1c2x0 hdl badI hpeq hchgLo hloss hsc0x1 hsf hcr0x0 hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf165 hh hres hep0 ha hg hzd hH hg1c2x0 badI hff hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf166 hres hzd hg1c2x0 badI hcf hpeq hmp hchgLo hdeq hloss hsc1x1 hmcap hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
          · exact transportLeaf167 hh hres hep0 hzd hg1c2x0 hpb1x1 badI hcf hpeq hmp hchgLo hdeq hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
          · exact transportLeaf168 hh hres hep0 hzd hg1c2x0 hpb2x1 badI hcf hpeq hmp hchgLo hdeq hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf169 hh hres ha hwp hH hg1c2x0 badI hff hpeq hchgLo hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf170 hh hep0 ha hyd hH hg1c2x0 hdl badI hff hpe0x1 hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf171 hh ho hep0 hyd hH hg1c2x0 hdl badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf172 hh ho hep0 hyd hH hg1c2x0 hdl hpb1x1 badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf173 hh ho hep0 hyd hH hg1c2x0 hdl hpb2x1 badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf174 ho hep0 hP hm hH hg1c2x0 hdl badI hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf175 hh hep0 hP ha hzd hH hg1c2x0 hdl badI hcf hff hpe0x0 hpeq hcr2x1 hchgLo hloss hsc1x1 hsf hwr hDeq hyy1 hg1c2x2
        · exact transportLeaf176 hh ho hep0 hyd hzd hH hg1c2x0 hdl badI hff hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c2x2

private theorem lossIX16416_zero_int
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
    24 * (g1 - R) ≤ 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) := by
  by_contra! bad
  have badI : 8 * k + 51 * x + 16 * zz + 2 * chg + 5 * (loss - k) + (35) + 1 ≤ 24 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf177 hh hres hchg hg hm hzd badI hff hpeq hloss hsc0x1 hmcap hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf178 hh hep0 hchg hg hzd hdl badI hff hpe0x1 hpeq hg1c0x0 hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hyy1 hg1c0x1
        · exact transportLeaf179 hh hep0 hchg hg hzd hdl badI hff hpeq hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf180 hh hres ha hchg hwp badI hff hpeq hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf181 hh hep0 ha hchg hwp hdl badI hff hpe0x1 hpe0x0 hpeq hg1c0x0 hloss hsc1x1 hsf hDeq hyy1 hg1c0x1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf182 hh hep0 ha hchg hg1_0 hyd hdl badI hcf hff hpeq hmp hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c0x1
          · exact transportLeaf183 hh ho hep0 hP hchg hm hdl hpb1x1 badI hcf hpeq hmp hg1c0x0 hloss hsf hwr hDeq hg1c0x1
          · exact transportLeaf184 hh hep0 hP hchg hg hdl hpb2x1 badI hcf hff hpeq hmp hg1c0x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf185 hh hres hchg hg hm hzd badI hff hpeq hcr2x1 hloss hsc0x1 hmcap hsf hSeq hwr hDeq hyy1 hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf186 hh hep0 hchg hg hzd hdl badI hff hpe0x1 hpeq hcr2x1 hg1c0x0 hloss hsc1x1 hmcap hsf hwr hDeq hyy1 hg1c0x1
        · exact transportLeaf187 hh hep0 hP hchg hg hzd hdl badI hcf hff hpeq hcr2x1 hg1c0x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf188 ho hep0 hP hchg hm hdl badI hcf hpeq hloss hsc0x1 hsf hDeq hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf189 hep0 hchg hzd hdl badI hpe0x0 hpeq hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf190 hres hep0 ha hzd hrg0x0 hH hdl hratio badI hVeq hpeq hchgLo hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hDeq hg1c1x2
            · exact transportLeaf191 hchg hzd hratio hrg1x0 badI hcf hVeq hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hmcap hsf hpb0x1 hSeq hwr hcr0x0 hDeq hg1c1x2
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf190 hres hep0 ha hzd hrg0x0 hH hdl hratio badI hVeq hpeq hchgLo hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hDeq hg1c1x2
            · exact transportLeaf192 hh hep0 hchg hzd hpb1x1 hratio hrg1x0 badI hcf hVeq hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c1x2
          · rcases hrg with hrg0x0 | hrg1x0
            · exact transportLeaf193 hres hep0 ha hchg hzd hrg0x0 hH hdl hratio badI hVeq hpeq hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hDeq hg1c1x2
            · exact transportLeaf194 hh hep0 hchg hzd hpb2x1 hratio hrg1x0 badI hcf hVeq hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf195 hh hep0 ha hchg hm hyd hH hdl badI hff hpeq hg1c1x0 hloss hsc0x1 hsf hcr1x0 hDeq hyy1 hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf196 hh ho hep0 hchg hyd hH hdl badI hff hpe0x1 hpe0x0 hpeq hg1c1x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf197 hh ho hep0 hchg hyd hH hdl badI hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf198 hh ho hep0 hchg hyd hH hdl hpb1x1 badI hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf199 hh ho hep0 hchg hyd hH hdl hpb2x1 badI hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf188 ho hep0 hP hchg hm hdl badI hcf hpeq hloss hsc0x1 hsf hDeq hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf200 ho hep0 hP hchg hzd hdl badI hcf hpe0x0 hpeq hcr2x1 hloss hsc1x1 hsf hwr hDeq hg1c1x2
        · exact transportLeaf201 hh ho hep0 hchg hyd hzd hH hdl badI hff hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c1x2
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf202 hh hep0 hP ha hm hH hg1c2x0 hdl badI hcf hff hpeq hchgLo hloss hsc0x1 hsf hDeq hyy1 hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf203 hh hep0 hg hzd hg1c2x0 hdl badI hff hpe0x1 hpeq hchgLo hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hyy1 hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf204 hep0 hzd hg1c2x0 hdl badI hcf hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hpb0x1 hwr hcr0x0 hDeq hg1c2x2
          · exact transportLeaf205 hh hep0 hzd hg1c2x0 hdl hpb1x1 badI hcf hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c2x2
          · exact transportLeaf206 hh hep0 hzd hg1c2x0 hdl hpb2x1 badI hcf hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf207 ho hep0 hm hyd hH hg1c2x0 hdl badI hpeq hchgLo hloss hsc0x1 hsf hcr1x0 hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf208 hh ho hep0 hyd hH hg1c2x0 hdl badI hff hpe0x1 hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf209 hh ho hep0 hyd hH hg1c2x0 hdl badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf210 hh ho hep0 hyd hH hg1c2x0 hdl hpb1x1 badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf211 hh ho hep0 hyd hH hg1c2x0 hdl hpb2x1 badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf212 hh hres hP ha hH hg1c2x0 badI hcf hff hpeq hchgLo hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf213 ho hep0 hg hzd hH hg1c2x0 hdl badI hpe0x0 hpeq hcr2x1 hchgLo hloss hsc1x1 hsf hwr hDeq hg1c2x2
        · exact transportLeaf214 hh hres ha hyd hzd hH hg1c2x0 badI hff hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c2x2

theorem TerminalPointRows.loss_I_X16416 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (az orderH charge : ℤ) (hH : 16 ≤ orderH)
    (ratioOrder : 4 * az = n.secondDenominator + 4 * n.terminalDenominator +
      3 * n.terminalVOrder - n.resultantDirection - n.finalSource)
    (chargeNonnegative : 0 ≤ charge) (chargeLower : n.secondNumerator - orderH ≤ charge)
    (g1ZeroOrH : n.secondNumerator ≤ 0 ∨ orderH ≤ n.secondNumerator)
    (g1HOr2H : n.secondNumerator ≤ orderH ∨ 2 * orderH ≤ n.secondNumerator)
    (ratioGap : 16 * az ≤ 5 * orderH ∨ 6 * orderH ≤ 16 * az) :
    24 * (n.secondNumerator - n.firstDirection) ≤ 8 * n.determinant + 51 * n.terminalDenominator + 16 * n.finalSource + 2 * charge + 5 * n.signedCost + k.lossIBonusX16416 := by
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusX16416, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossIX16416_exterior_int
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusX16416, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossIX16416_high_int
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusX16416, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossIX16416_exception_int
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusX16416, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossIX16416_three_int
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusX16416, mul_one] at hsc hpe hpb ⊢
    have hgoal := lossIX16416_one_int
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusX16416, mul_one] at hsc hpe hpb ⊢
    have hgoal := lossIX16416_zero_int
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
