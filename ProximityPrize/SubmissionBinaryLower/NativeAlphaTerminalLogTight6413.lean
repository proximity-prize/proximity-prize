import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalGlobalSums6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLogNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLogErrorOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPowerOrders6407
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

/-- Tighter logarithmic-derivative site bonuses for `2*g1 - 8*D + (loss - k) - 3*Y`. -/
def TerminalSiteKind.logTightBonus : TerminalSiteKind → ℤ
  | .three => 6
  | .one => -6
  | .zero => -8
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

private theorem transportLeaf0 {a h o g1 P wp m yy zz e2 k kr loss R x sc ep : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ h) (u4 : 0 ≤ m) (u5 : 0 ≤ o) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : g1 = 0) (u10 : k = 2 * kr) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : x = e2 + wp) (u15 : yy ≤ 1) : False := by
  omega

private theorem transportLeaf1 {a h o g1 P wp m yy zz e2 th k kr loss R x sc : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ P) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 2 * m ≤ th) (u5 : P = e2 + 2 * wp) (u6 : a + h = 2 * o + yy) (u7 : g1 = 0) (u8 : k = 2 * kr) (u9 : loss ≤ 0) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th - m - a = 2 * R) (u14 : x = e2 + wp) (u15 : yy ≤ 1) : False := by
  omega

private theorem transportLeaf2 {a h o g g1 P wp m yy zz e2 th k kr loss R x sc ep : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : P = e2 + 2 * wp) (u6 : a + h = 2 * o + yy) (u7 : ep ≤ a + 2 * R) (u8 : ep ≤ th - m) (u9 : g1 = 0) (u10 : k = 2 * kr) (u11 : loss ≤ 2 * m - th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th = o + 2 * g) (u15 : x = e2 + wp) (u16 : yy ≤ 1) : False := by
  omega

private theorem transportLeaf3 {o g g1 zd P wp zz e2 k kr loss R fw x sc pb : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ P) (u2 : 0 ≤ g) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : P = e2 + 2 * wp) (u6 : fw = wp + (R - g1)) (u7 : g - R - pb ≤ P) (u8 : g1 = 0) (u9 : k = 2 * kr) (u10 : loss = -(o + 2 * fw)) (u11 : o = 2 * e2 + zz) (u12 : pb = 0) (u13 : sc = k + R - g1) (u14 : wp = g + zd) (u15 : x = e2 + wp) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf4 {a h o g g1 P wp m zz e2 th k kr loss R x sc ep pb : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ h) (u5 : 0 ≤ o) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : P = e2 + 2 * wp) (u8 : g - R - pb ≤ P) (u9 : g1 = 0) (u10 : k = 2 * kr) (u11 : loss ≤ 2 * m - th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf5 {a h o g g1 zd P wp m yy zz e2 th k kr loss R fw x sc ep pb : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ g) (u4 : 0 ≤ h) (u5 : 0 ≤ th - ep - h) (u6 : 0 ≤ zd) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = 0) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g + zd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) : False := by
  omega

private theorem transportLeaf6 {a h o g g1 P wp m yy zz e2 th k kr loss R x sc : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ P) (u2 : 0 ≤ g) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 2 * m ≤ th) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : g1 = 0) (u9 : k = 2 * kr) (u10 : loss ≤ 0) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : x = e2 + wp) (u16 : yy ≤ 1) : False := by
  omega

private theorem transportLeaf7 {a h o g1 P wp m yy zz e2 th k kr loss R fw x sc ep : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : P = e2 + 2 * wp) (u6 : a + h = 2 * o + yy) (u7 : ep ≤ a + 2 * R) (u8 : ep ≤ th - m) (u9 : g1 = 0) (u10 : k = 2 * kr) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : x = e2 + wp) (u16 : yy ≤ 1) : False := by
  omega

private theorem transportLeaf8 {o g g1 yd P wp zz e2 k kr loss R fw x sc pb : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ P) (u2 : 0 ≤ g) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : P = e2 + 2 * wp) (u6 : fw = wp + (R - g1)) (u7 : g - R - pb ≤ P) (u8 : g1 = 0) (u9 : k = 2 * kr) (u10 : loss = -(o + 2 * fw)) (u11 : o = 2 * e2 + zz) (u12 : pb = 0) (u13 : sc = k + R - g1) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf9 {a h o g g1 yd P wp m zz e2 th k kr loss R fw x sc ep pb : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ g) (u4 : 0 ≤ h) (u5 : 0 ≤ o) (u6 : 0 ≤ yd) (u7 : 2 * pb - (th - ep - h) = 0) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 0) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : th ≤ 2 * m) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf10 {a h o g g1 yd P wp m yy zz e2 th k kr loss R fw x sc ep pb : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 0 ≤ th - ep - h) (u6 : 0 ≤ yd) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = 0) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) : False := by
  omega

private theorem transportLeaf11 {a h o g1 P wp m yy zz e2 k kr loss R x sc ep : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ h) (u5 : 0 ≤ m) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : g1 = 0) (u10 : k = 2 * kr) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : x = e2 + wp) (u15 : yy ≤ 1) : False := by
  omega

private theorem transportLeaf12 {o g g1 yd zd P wp m zz e2 th k kr loss R fw x sc pb : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ P) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : P = e2 + 2 * wp) (u5 : fw = wp + (R - g1)) (u6 : g + zd = g1 + yd) (u7 : g + zd ≤ wp) (u8 : g - R - pb ≤ P) (u9 : g1 = 0) (u10 : k = 2 * kr) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : th ≤ 2 * m) (u18 : x = e2 + wp) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf13 {a h o g g1 zd P wp m yy zz e2 th k kr loss R fw x sc ep pb : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ g) (u4 : 0 ≤ h) (u5 : 0 ≤ th - ep - h) (u6 : 0 ≤ zd) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd ≤ wp) (u12 : g - R - pb ≤ P) (u13 : g1 = 0) (u14 : k = 2 * kr) (u15 : loss = -(o + 2 * fw)) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th - m - a = 2 * R) (u19 : th = o + 2 * g) (u20 : x = e2 + wp) (u21 : yy ≤ 1) : False := by
  omega

private theorem transportLeaf14 {o g1 wp m zz e2 k kr loss R fw x sc ep : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ wp) (u5 : 2 * ep ≤ k) (u6 : fw = wp + (R - g1)) (u7 : g1 = 0) (u8 : k = 2 * kr) (u9 : loss = -(o + 2 * fw)) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : x = e2 + wp) (u13 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf15 {o g1 P wp m zz e2 k kr loss R fw x sc ep : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 2 * ep ≤ k) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : g1 = 0) (u9 : k = 2 * kr) (u10 : loss = -(o + 2 * fw)) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : x = e2 + wp) (u14 : zz = 1) : False := by
  omega

private theorem transportLeaf16 {h o g1 P wp m zz e2 th k kr loss R fw x sc ep : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 0 ≤ th - ep - h) (u6 : 2 * ep ≤ k) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g1 = 0) (u10 : k = 2 * kr) (u11 : loss = -(o + 2 * fw)) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th ≤ 2 * m) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  omega

private theorem transportLeaf17 {o g g1 zd wp m zz e2 th k kr loss R fw x sc ep : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ m) (u3 : 0 ≤ zd) (u4 : 2 * ep ≤ k) (u5 : 2 * m ≤ th) (u6 : fw = wp + (R - g1)) (u7 : g + zd ≤ wp) (u8 : g1 = 0) (u9 : k = 2 * kr) (u10 : loss = -(o + 2 * fw)) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th = o + 2 * g) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  omega

private theorem transportLeaf18 {o g g1 zd wp m zz e2 th k kr loss R fw x sc ep : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ m) (u3 : 0 ≤ zd) (u4 : 2 * ep ≤ k) (u5 : fw = wp + (R - g1)) (u6 : g + zd ≤ wp) (u7 : g1 = 0) (u8 : k = 2 * kr) (u9 : loss = -(o + 2 * fw)) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th = o + 2 * g) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  omega

private theorem transportLeaf19 {o g1 P wp m zz e2 th k kr loss R fw x sc ep : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ o) (u4 : 2 * ep ≤ k) (u5 : P = e2 + 2 * wp) (u6 : fw = wp + (R - g1)) (u7 : g1 = 0) (u8 : k = 2 * kr) (u9 : loss = -(o + 2 * fw)) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th ≤ 2 * m) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  omega

private theorem transportLeaf20 {a o g g1 zd wp m zz e2 k kr loss R fw x Vv sc ep : ℤ} (u0 : 0 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ g) (u4 : 0 ≤ m) (u5 : 0 ≤ o) (u6 : 0 ≤ zd) (u7 : 2 * ep ≤ k) (u8 : 32 ≤ g1) (u9 : Vv = kr - 2 * x) (u10 : fw = wp + (R - g1)) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 0) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf21 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep : ℤ} (u0 : 0 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ g) (u4 : 0 ≤ o) (u5 : 0 ≤ zd) (u6 : 2 * ep ≤ k) (u7 : 32 ≤ g1) (u8 : Vv = kr - 2 * x) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf22 {a o g g1 zd wp m zz e2 th k kr loss R x Vv sc ep : ℤ} (u0 : 0 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ zd) (u4 : 2 * ep ≤ k) (u5 : Vv = kr - 2 * x) (u6 : k = 2 * kr) (u7 : loss ≤ 2 * m - th) (u8 : m ≤ 2 * th) (u9 : o = 2 * e2 + zz) (u10 : sc = k + R - g1) (u11 : th - m - a = 2 * R) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf23 {a o g1 yd zd wp m zz e2 k kr loss R fw x Vv sc ep : ℤ} (u0 : 0 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ yd) (u6 : 0 ≤ zd) (u7 : 2 * ep ≤ k) (u8 : 32 ≤ g1) (u9 : Vv = kr - 2 * x) (u10 : fw = wp + (R - g1)) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 0) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf24 {a o g1 yd zd wp m zz e2 k kr loss R fw x Vv sc ep : ℤ} (u0 : 0 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 0 ≤ zd) (u6 : 2 * ep ≤ k) (u7 : 32 ≤ g1) (u8 : Vv = kr - 2 * x) (u9 : ep ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf25 {a o g1 yd zd wp m zz e2 th k kr loss R fw x Vv sc ep : ℤ} (u0 : 0 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 2 * ep ≤ k) (u6 : 32 ≤ g1) (u7 : Vv = kr - 2 * x) (u8 : fw = wp + (R - g1)) (u9 : k = 2 * kr) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th - m - a = 2 * R) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf26 {a o g1 zd wp m zz e2 k kr loss R fw x Vv sc ep : ℤ} (u0 : 0 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ wp) (u6 : 0 ≤ zd) (u7 : 2 * ep ≤ k) (u8 : 32 ≤ g1) (u9 : Vv = kr - 2 * x) (u10 : fw = wp + (R - g1)) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 0) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf27 {a o g g1 yd zd wp m zz e2 k kr loss R fw x Vv sc ep : ℤ} (u0 : 0 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 0 ≤ zd) (u6 : 2 * ep ≤ k) (u7 : 32 ≤ g1) (u8 : Vv = kr - 2 * x) (u9 : ep ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf28 {a o g g1 yd zd wp m zz e2 th k kr loss R fw x Vv sc ep : ℤ} (u0 : 0 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 2 * ep ≤ k) (u6 : 32 ≤ g1) (u7 : Vv = kr - 2 * x) (u8 : fw = wp + (R - g1)) (u9 : g + zd = g1 + yd) (u10 : g + zd ≤ wp) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf29 {o g yd zd wp m zz e2 k loss x ep : ℤ} (u0 : 0 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ g) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ yd) (u6 : 0 ≤ zd) (u7 : 2 * ep ≤ k) (u8 : loss ≤ 0) (u9 : o = 2 * e2 + zz) (u10 : wp = g + zd) (u11 : x = e2 + wp) (u12 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12]

private theorem transportLeaf30 {o g yd zd wp m zz e2 th k loss x ep : ℤ} (u0 : 0 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ g) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 0 ≤ zd) (u6 : 2 * ep ≤ k) (u7 : loss ≤ 2 * m - th) (u8 : m ≤ 2 * th) (u9 : o = 2 * e2 + zz) (u10 : th = o + 2 * g) (u11 : wp = g + zd) (u12 : x = e2 + wp) (u13 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf31 {o yd wp m zz e2 k loss x ep : ℤ} (u0 : 0 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ wp) (u5 : 0 ≤ yd) (u6 : 2 * ep ≤ k) (u7 : loss ≤ 0) (u8 : o = 2 * e2 + zz) (u9 : x = e2 + wp) (u10 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10]

private theorem transportLeaf32 {o yd wp m zz e2 th k loss x ep : ℤ} (u0 : 0 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ o) (u3 : 0 ≤ wp) (u4 : 0 ≤ yd) (u5 : 2 * ep ≤ k) (u6 : ep ≤ th - m) (u7 : loss ≤ 2 * m - th) (u8 : m ≤ 2 * th) (u9 : o = 2 * e2 + zz) (u10 : x = e2 + wp) (u11 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11]

private theorem transportLeaf33 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep : ℤ} (u0 : 0 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 2 * ep ≤ k) (u6 : 32 ≤ g1) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g1 + yd ≤ g + zd) (u10 : loss = -(o + 2 * fw)) (u11 : o = 2 * e2 + zz) (u12 : th - m - a = 2 * R) (u13 : th = o + 2 * g) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zd = 0) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf34 {o yd P wp m zz e2 k loss x ep : ℤ} (u0 : 0 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ yd) (u6 : 2 * ep ≤ k) (u7 : P = e2 + 2 * wp) (u8 : loss ≤ 0) (u9 : o = 2 * e2 + zz) (u10 : x = e2 + wp) (u11 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11]

private theorem transportLeaf35 {o g yd zd wp m zz e2 th k loss x ep : ℤ} (u0 : 0 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ g) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 0 ≤ zd) (u6 : 2 * ep ≤ k) (u7 : g + zd ≤ wp) (u8 : loss ≤ 2 * m - th) (u9 : m ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : th = o + 2 * g) (u12 : x = e2 + wp) (u13 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf36 {o g g1 zd wp zz e2 k kr loss R fw x sc : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : fw = wp + (R - g1)) (u5 : g1 = 0) (u6 : k = 2 * kr) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 0) (u9 : o = 2 * e2 + zz) (u10 : sc = k + R - g1) (u11 : wp = g + zd) (u12 : x = e2 + wp) (u13 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf37 {o g g1 zd wp m zz e2 th k kr loss R fw x sc ep : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ g) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : ep ≤ th - m) (u6 : fw = wp + (R - g1)) (u7 : g1 = 0) (u8 : k = 2 * kr) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf38 {a o g g1 zd wp m zz e2 th k kr loss R fw x sc : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ zd) (u2 : a = 0) (u3 : fw = wp + (R - g1)) (u4 : g1 = 0) (u5 : k = 2 * kr) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 2 * m - th) (u8 : m ≤ 2 * th) (u9 : o = 2 * e2 + zz) (u10 : sc = k + R - g1) (u11 : th - m - a = 2 * R) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf39 {o g1 wp zz e2 k kr loss R fw x sc : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ o) (u2 : 0 ≤ wp) (u3 : fw = wp + (R - g1)) (u4 : g1 = 0) (u5 : k = 2 * kr) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 0) (u8 : o = 2 * e2 + zz) (u9 : sc = k + R - g1) (u10 : x = e2 + wp) (u11 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11]

private theorem transportLeaf40 {a o g1 wp m zz e2 th k kr loss R x sc ep : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ o) (u3 : 0 ≤ wp) (u4 : a = 0) (u5 : ep ≤ a + 2 * R) (u6 : ep ≤ th - m) (u7 : g1 = 0) (u8 : k = 2 * kr) (u9 : loss ≤ 2 * m - th) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : x = e2 + wp) (u13 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf41 {a o g g1 P wp m zz e2 th k kr loss R fw x sc pb : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ o) (u2 : 0 ≤ wp) (u3 : P = e2 + 2 * wp) (u4 : a = 0) (u5 : fw = wp + (R - g1)) (u6 : g - R - pb ≤ P) (u7 : g1 = 0) (u8 : k = 2 * kr) (u9 : loss = -(o + 2 * fw)) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : pb = 0) (u13 : sc = k + R - g1) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf42 {a h o g g1 P wp m zz e2 th k kr loss R fw x sc ep pb : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ wp) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : P = e2 + 2 * wp) (u7 : a = 0) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 = 0) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf43 {a h o g g1 P wp m yy zz e2 th k kr loss R fw x sc ep pb : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ o) (u4 : 0 ≤ yy) (u5 : 2 * pb - (th - ep - h) = 1) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : a = 0) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 0) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : zz = 0) : False := by
  omega

private theorem transportLeaf44 {o g1 P wp zz e2 k kr loss R fw x sc : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ P) (u2 : 0 ≤ o) (u3 : P = e2 + 2 * wp) (u4 : fw = wp + (R - g1)) (u5 : g1 = 0) (u6 : k = 2 * kr) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 0) (u9 : o = 2 * e2 + zz) (u10 : sc = k + R - g1) (u11 : x = e2 + wp) (u12 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12]

private theorem transportLeaf45 {o g g1 zd P wp m zz e2 th k kr loss R fw x sc ep : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : P = e2 + 2 * wp) (u6 : ep ≤ th - m) (u7 : fw = wp + (R - g1)) (u8 : g + zd ≤ wp) (u9 : g1 = 0) (u10 : k = 2 * kr) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf46 {a o g g1 zd wp m zz e2 th k kr loss R fw x sc : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ zd) (u2 : a = 0) (u3 : fw = wp + (R - g1)) (u4 : g + zd ≤ wp) (u5 : g1 = 0) (u6 : k = 2 * kr) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th) (u9 : m ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th - m - a = 2 * R) (u13 : th = o + 2 * g) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf47 {a o g1 zd P wp zz e2 k kr loss R fw x Vv sc : ℤ} (u0 : 0 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ P) (u2 : 0 ≤ a + zz + 4 * sc) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 32 ≤ g1) (u6 : P = e2 + 2 * wp) (u7 : Vv = kr - 2 * x) (u8 : a = 0) (u9 : fw = wp + (R - g1)) (u10 : k = 2 * kr) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf48 {a o g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep : ℤ} (u0 : 0 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 2 * ep ≤ k) (u6 : 32 ≤ g1) (u7 : P = e2 + 2 * wp) (u8 : Vv = kr - 2 * x) (u9 : a = 0) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf49 {a o g g1 zd wp m zz e2 th k kr loss R x Vv sc ep : ℤ} (u0 : 0 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ zd) (u3 : 2 * ep ≤ k) (u4 : Vv = kr - 2 * x) (u5 : a = 0) (u6 : k = 2 * kr) (u7 : loss ≤ 2 * m - th) (u8 : m ≤ 2 * th) (u9 : o = 2 * e2 + zz) (u10 : sc = k + R - g1) (u11 : th - m - a = 2 * R) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  omega

private theorem transportLeaf50 {a o g1 yd zd wp zz e2 k kr loss R fw x Vv sc : ℤ} (u0 : 0 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ a + zz + 4 * sc) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 32 ≤ g1) (u6 : Vv = kr - 2 * x) (u7 : a = 0) (u8 : fw = wp + (R - g1)) (u9 : k = 2 * kr) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf51 {a o g1 yd zd wp m zz e2 k kr loss R fw x Vv sc ep : ℤ} (u0 : 0 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 0 ≤ zd) (u6 : 2 * ep ≤ k) (u7 : 32 ≤ g1) (u8 : Vv = kr - 2 * x) (u9 : ep ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf52 {a o g1 yd zd wp m zz e2 th k kr loss R fw x Vv sc ep : ℤ} (u0 : 0 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 2 * ep ≤ k) (u6 : 32 ≤ g1) (u7 : Vv = kr - 2 * x) (u8 : fw = wp + (R - g1)) (u9 : k = 2 * kr) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th - m - a = 2 * R) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf53 {a o g g1 yd zd wp m zz e2 k kr loss R fw x Vv sc ep : ℤ} (u0 : 0 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 0 ≤ zd) (u6 : 2 * ep ≤ k) (u7 : 32 ≤ g1) (u8 : Vv = kr - 2 * x) (u9 : ep ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf54 {a o g g1 yd zd wp m zz e2 th k kr loss R fw x Vv sc ep : ℤ} (u0 : 0 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 2 * ep ≤ k) (u6 : 32 ≤ g1) (u7 : Vv = kr - 2 * x) (u8 : fw = wp + (R - g1)) (u9 : g + zd = g1 + yd) (u10 : g + zd ≤ wp) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf55 {a o g g1 yd zd wp m zz e2 th k loss R fw x sc : ℤ} (u0 : 0 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u1 : 0 ≤ a + zz + 4 * sc) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 0 ≤ zd) (u6 : 2 * m ≤ th) (u7 : a = 0) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  omega

private theorem transportLeaf56 {o g yd zd P wp m zz e2 th k loss x ep : ℤ} (u0 : 0 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 2 * ep ≤ k) (u6 : P = e2 + 2 * wp) (u7 : loss ≤ 2 * m - th) (u8 : m ≤ 2 * th) (u9 : o = 2 * e2 + zz) (u10 : th = o + 2 * g) (u11 : wp = g + zd) (u12 : x = e2 + wp) (u13 : zd = 0) (u14 : zz = 1) : False := by
  omega

private theorem transportLeaf57 {o g1 yd wp m zz e2 k loss x ep : ℤ} (u0 : 0 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 2 * ep ≤ k) (u6 : 32 ≤ g1) (u7 : loss ≤ 0) (u8 : o = 2 * e2 + zz) (u9 : wp = g1 + yd) (u10 : x = e2 + wp) (u11 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11]

private theorem transportLeaf58 {o g1 yd wp m zz e2 th k loss x ep : ℤ} (u0 : 0 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * ep ≤ k) (u5 : 32 ≤ g1) (u6 : ep ≤ th - m) (u7 : loss ≤ 2 * m - th) (u8 : m ≤ 2 * th) (u9 : o = 2 * e2 + zz) (u10 : wp = g1 + yd) (u11 : x = e2 + wp) (u12 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12]

private theorem transportLeaf59 {a o g1 yd wp m zz e2 th k loss R fw x ep : ℤ} (u0 : 0 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * ep ≤ k) (u5 : 32 ≤ g1) (u6 : a = 0) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : th - m - a = 2 * R) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf60 {o g g1 yd zd wp m zz e2 k loss x ep : ℤ} (u0 : 0 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 2 * ep ≤ k) (u6 : 32 ≤ g1) (u7 : g + zd = g1 + yd) (u8 : g + zd ≤ wp) (u9 : loss ≤ 0) (u10 : o = 2 * e2 + zz) (u11 : x = e2 + wp) (u12 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12]

private theorem transportLeaf61 {o g g1 yd zd wp m zz e2 th k loss x ep : ℤ} (u0 : 0 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 2 * ep ≤ k) (u6 : 32 ≤ g1) (u7 : g + zd = g1 + yd) (u8 : g + zd ≤ wp) (u9 : loss ≤ 2 * m - th) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : th = o + 2 * g) (u13 : x = e2 + wp) (u14 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf62 {a h o g g1 zd wp m yy zz e2 th k kr loss R x sc : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 0 ≤ zd) (u4 : a + h = 2 * o + yy) (u5 : g1 = 0) (u6 : k = 2 * kr) (u7 : loss ≤ 2 * m - th) (u8 : m ≤ 2 * th) (u9 : o = 2 * e2 + zz) (u10 : sc = k + R - g1) (u11 : th - m - a = 2 * R) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : yy ≤ 1) (u16 : zz = 0) : False := by
  omega

private theorem transportLeaf63 {a h o g g1 yd wp m yy zz e2 th k kr loss R x sc ep : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ g1) (u3 : 0 ≤ h) (u4 : 0 ≤ yd) (u5 : 1 ≤ a) (u6 : a + h = 2 * o + yy) (u7 : ep ≤ a + 2 * R) (u8 : ep ≤ th - m) (u9 : k = 2 * kr) (u10 : loss ≤ 2 * m - th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th = o + 2 * g) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 0) : False := by
  omega

private theorem transportLeaf64 {a o g g1 P wp m zz e2 th k kr loss R x sc pb : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 1 ≤ a) (u4 : P = e2 + 2 * wp) (u5 : g - R - pb ≤ P) (u6 : g1 = 0) (u7 : k = 2 * kr) (u8 : loss ≤ 2 * m - th) (u9 : o = 2 * e2 + zz) (u10 : pb = 0) (u11 : sc = k + R - g1) (u12 : th - m - a = 2 * R) (u13 : th = o + 2 * g) (u14 : x = e2 + wp) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf65 {a h o g g1 P wp m zz e2 th k kr loss R x sc ep pb : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 1 ≤ a) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : P = e2 + 2 * wp) (u8 : g - R - pb ≤ P) (u9 : g1 = 0) (u10 : k = 2 * kr) (u11 : loss ≤ 2 * m - th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf66 {h o g g1 yd P wp m zz e2 th k kr loss R fw x sc ep pb : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ h) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ yd) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : k = 2 * kr) (u11 : loss = -(o + 2 * fw)) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th = o + 2 * g) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  omega

private theorem transportLeaf67 {o g g1 zd wp zz e2 k kr loss R fw x sc : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : fw = wp + (R - g1)) (u5 : g + zd ≤ wp) (u6 : g1 = 0) (u7 : k = 2 * kr) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 0) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : x = e2 + wp) (u13 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf68 {o g g1 zd wp m zz e2 th k kr loss R fw x sc ep : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ zd) (u3 : ep ≤ th - m) (u4 : fw = wp + (R - g1)) (u5 : g + zd ≤ wp) (u6 : g1 = 0) (u7 : k = 2 * kr) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th = o + 2 * g) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf69 {a h o g g1 zd wp m yy zz e2 th k kr loss R x sc : ℤ} (u0 : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 0 ≤ zd) (u4 : a + h = 2 * o + yy) (u5 : g + zd ≤ wp) (u6 : g1 = 0) (u7 : k = 2 * kr) (u8 : loss ≤ 2 * m - th) (u9 : m ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th - m - a = 2 * R) (u13 : th = o + 2 * g) (u14 : x = e2 + wp) (u15 : yy ≤ 1) (u16 : zz = 0) : False := by
  omega

private theorem transportLeaf70 {a o g1 zd P wp m zz e2 k kr loss R fw x Vv sc ep : ℤ} (u0 : 0 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ zd) (u6 : 1 ≤ a) (u7 : 2 * ep ≤ k) (u8 : 32 ≤ g1) (u9 : P = e2 + 2 * wp) (u10 : Vv = kr - 2 * x) (u11 : fw = wp + (R - g1)) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 0) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf71 {a o g1 zd P wp m zz e2 th k kr loss R x Vv sc ep : ℤ} (u0 : 0 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a + zz + 4 * sc) (u4 : 0 ≤ o) (u5 : 0 ≤ zd) (u6 : 1 ≤ a) (u7 : 2 * ep ≤ k) (u8 : 32 ≤ g1) (u9 : P = e2 + 2 * wp) (u10 : Vv = kr - 2 * x) (u11 : ep ≤ a + 2 * R) (u12 : ep ≤ th - m) (u13 : k = 2 * kr) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf72 {a o g g1 zd P wp m zz e2 th k kr loss R x Vv sc ep pb : ℤ} (u0 : 0 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ zd) (u3 : 1 ≤ a) (u4 : 2 * ep ≤ k) (u5 : P = e2 + 2 * wp) (u6 : Vv = kr - 2 * x) (u7 : g - R - pb ≤ P) (u8 : k = 2 * kr) (u9 : loss ≤ 2 * m - th) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : pb = 0) (u13 : sc = k + R - g1) (u14 : th = o + 2 * g) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf73 {a h o g g1 zd P wp m zz e2 th k kr loss R x Vv sc ep pb : ℤ} (u0 : 0 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ h) (u3 : 0 ≤ zd) (u4 : 1 ≤ a) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : P = e2 + 2 * wp) (u8 : Vv = kr - 2 * x) (u9 : g - R - pb ≤ P) (u10 : k = 2 * kr) (u11 : loss ≤ 2 * m - th) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf74 {a h o g g1 zd P wp m zz e2 th k kr loss R x Vv sc ep pb : ℤ} (u0 : 0 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ h) (u3 : 0 ≤ zd) (u4 : 1 ≤ a) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : P = e2 + 2 * wp) (u8 : Vv = kr - 2 * x) (u9 : g - R - pb ≤ P) (u10 : k = 2 * kr) (u11 : loss ≤ 2 * m - th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf75 {a h o g1 yd zd wp yy zz e2 k kr loss R fw x Vv sc : ℤ} (u0 : 0 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ a + zz + 4 * sc) (u2 : 0 ≤ h) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 1 ≤ a) (u6 : 32 ≤ g1) (u7 : Vv = kr - 2 * x) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : k = 2 * kr) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf76 {a h o g1 yd zd wp m yy zz e2 th k kr loss R fw x Vv sc ep : ℤ} (u0 : 0 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ h) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 1 ≤ a) (u6 : 2 * ep ≤ k) (u7 : 32 ≤ g1) (u8 : Vv = kr - 2 * x) (u9 : a + h = 2 * o + yy) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : wp = g1 + yd) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf77 {a h o g1 yd zd wp m yy zz e2 th k kr loss R fw x Vv sc ep : ℤ} (u0 : 0 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ h) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 1 ≤ a) (u6 : 2 * ep ≤ k) (u7 : 32 ≤ g1) (u8 : Vv = kr - 2 * x) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : wp = g1 + yd) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf78 {a h o g1 zd P wp m yy zz e2 k kr loss R fw x Vv sc ep : ℤ} (u0 : 0 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ h) (u4 : 0 ≤ m) (u5 : 0 ≤ zd) (u6 : 1 ≤ a) (u7 : 2 * ep ≤ k) (u8 : 32 ≤ g1) (u9 : P = e2 + 2 * wp) (u10 : Vv = kr - 2 * x) (u11 : a + h = 2 * o + yy) (u12 : fw = wp + (R - g1)) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 0) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf79 {a h o g1 zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep : ℤ} (u0 : 0 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ h) (u4 : 0 ≤ zd) (u5 : 1 ≤ a) (u6 : 2 * ep ≤ k) (u7 : 32 ≤ g1) (u8 : P = e2 + 2 * wp) (u9 : Vv = kr - 2 * x) (u10 : a + h = 2 * o + yy) (u11 : ep ≤ th - m) (u12 : fw = wp + (R - g1)) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf80 {a h o g g1 yd zd wp m yy zz e2 th k kr loss R fw x Vv sc ep : ℤ} (u0 : 0 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ h) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 1 ≤ a) (u6 : 2 * ep ≤ k) (u7 : 32 ≤ g1) (u8 : Vv = kr - 2 * x) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th - m - a = 2 * R) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf81 {a h o yd P wp m yy zz e2 k loss x ep : ℤ} (u0 : 0 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ h) (u4 : 0 ≤ m) (u5 : 0 ≤ yd) (u6 : 1 ≤ a) (u7 : 2 * ep ≤ k) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : loss ≤ 0) (u11 : o = 2 * e2 + zz) (u12 : x = e2 + wp) (u13 : yy ≤ 1) (u14 : zz = 1) : False := by
  omega

private theorem transportLeaf82 {a h o g yd zd wp m yy zz e2 th k loss x ep : ℤ} (u0 : 0 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ h) (u3 : 0 ≤ yd) (u4 : 1 ≤ a) (u5 : 2 * ep ≤ k) (u6 : a + h = 2 * o + yy) (u7 : loss ≤ 2 * m - th) (u8 : m ≤ 2 * th) (u9 : o = 2 * e2 + zz) (u10 : th = o + 2 * g) (u11 : th ≤ 2 * m) (u12 : wp = g + zd) (u13 : x = e2 + wp) (u14 : yy ≤ 1) (u15 : zd = 0) (u16 : zz = 1) : False := by
  omega

private theorem transportLeaf83 {a h o g1 yd wp m yy zz e2 k loss x ep : ℤ} (u0 : 0 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ h) (u3 : 0 ≤ m) (u4 : 0 ≤ yd) (u5 : 1 ≤ a) (u6 : 2 * ep ≤ k) (u7 : 32 ≤ g1) (u8 : a + h = 2 * o + yy) (u9 : loss ≤ 0) (u10 : o = 2 * e2 + zz) (u11 : wp = g1 + yd) (u12 : x = e2 + wp) (u13 : yy ≤ 1) (u14 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf84 {a h o g1 yd wp m yy zz e2 th k loss x ep : ℤ} (u0 : 0 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ h) (u3 : 0 ≤ m) (u4 : 0 ≤ yd) (u5 : 1 ≤ a) (u6 : 2 * ep ≤ k) (u7 : 32 ≤ g1) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ th - m) (u10 : loss ≤ 2 * m - th) (u11 : o = 2 * e2 + zz) (u12 : wp = g1 + yd) (u13 : x = e2 + wp) (u14 : yy ≤ 1) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf85 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep : ℤ} (u0 : 0 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ h) (u3 : 0 ≤ yd) (u4 : 1 ≤ a) (u5 : 2 * ep ≤ k) (u6 : 32 ≤ g1) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th - m - a = 2 * R) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf86 {a h o g g1 yd zd wp m yy zz e2 k loss x ep : ℤ} (u0 : 0 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ h) (u3 : 0 ≤ m) (u4 : 0 ≤ yd) (u5 : 1 ≤ a) (u6 : 2 * ep ≤ k) (u7 : 32 ≤ g1) (u8 : a + h = 2 * o + yy) (u9 : g + zd = g1 + yd) (u10 : g + zd ≤ wp) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : x = e2 + wp) (u14 : yy ≤ 1) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf87 {a h o g g1 yd zd wp m yy zz e2 th k loss x ep : ℤ} (u0 : 0 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ h) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 1 ≤ a) (u6 : 2 * ep ≤ k) (u7 : 32 ≤ g1) (u8 : a + h = 2 * o + yy) (u9 : g + zd = g1 + yd) (u10 : g + zd ≤ wp) (u11 : loss ≤ 2 * m - th) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th = o + 2 * g) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf88 {o g g1 zd wp m zz e2 th k kr loss R fw x sc : ℤ} (u0 : -6 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : fw = wp + (R - g1)) (u4 : g1 = 0) (u5 : k = 2 * kr) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 0) (u8 : m + 4 ≤ 2 * th) (u9 : o = 2 * e2 + zz) (u10 : sc = k + R - g1) (u11 : th = o + 2 * g) (u12 : wp = g + zd) (u13 : x = e2 + wp) (u14 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf89 {o g g1 zd wp m zz e2 th k kr loss R fw x sc ep : ℤ} (u0 : -6 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ zd) (u3 : ep ≤ th - m) (u4 : fw = wp + (R - g1)) (u5 : g1 = 0) (u6 : k = 2 * kr) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th) (u9 : m + 4 ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf90 {a o g g1 zd wp m zz e2 th k kr loss R fw x sc : ℤ} (u0 : -6 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ zd) (u2 : a = 1) (u3 : fw = wp + (R - g1)) (u4 : g1 = 0) (u5 : k = 2 * kr) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 2 * m - th) (u8 : m + 4 ≤ 2 * th) (u9 : o = 2 * e2 + zz) (u10 : sc = k + R - g1) (u11 : th - m - a = 2 * R) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf91 {a h o g1 yd wp yy zz e2 k kr loss R fw x sc : ℤ} (u0 : -6 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ g1) (u2 : 0 ≤ yd) (u3 : 2 ≤ h) (u4 : a + h = 2 * o + yy) (u5 : a = 1) (u6 : fw = wp + (R - g1)) (u7 : k = 2 * kr) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 0) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : wp = g1 + yd) (u13 : x = e2 + wp) (u14 : yy ≤ 1) (u15 : zz = 0) : False := by
  omega

private theorem transportLeaf92 {a h o g1 wp m yy zz e2 th k kr loss R fw x sc ep : ℤ} (u0 : -6 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ wp) (u3 : 2 ≤ h) (u4 : a + h = 2 * o + yy) (u5 : a = 1) (u6 : ep ≤ a + 2 * R) (u7 : fw = wp + (R - g1)) (u8 : g1 = 0) (u9 : k = 2 * kr) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : m + 4 ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf93 {a h o g g1 P wp m yy zz e2 th k kr loss R fw x sc pb : ℤ} (u0 : -6 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ wp) (u2 : 2 ≤ h) (u3 : P = e2 + 2 * wp) (u4 : a + h = 2 * o + yy) (u5 : a = 1) (u6 : fw = wp + (R - g1)) (u7 : g - R - pb ≤ P) (u8 : g1 = 0) (u9 : k = 2 * kr) (u10 : loss = -(o + 2 * fw)) (u11 : m + 4 ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : pb = 0) (u14 : sc = k + R - g1) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf94 {a h o g g1 P wp m yy zz e2 th k kr loss R fw x sc ep pb : ℤ} (u0 : -6 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ wp) (u3 : 2 * pb - (th - ep - h) = 0) (u4 : 2 ≤ h) (u5 : P = e2 + 2 * wp) (u6 : a + h = 2 * o + yy) (u7 : a = 1) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 = 0) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : m + 4 ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf95 {a h o g g1 P wp m yy zz e2 th k kr loss R fw x sc ep pb : ℤ} (u0 : -6 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ wp) (u3 : 2 * pb - (th - ep - h) = 1) (u4 : 2 ≤ h) (u5 : P = e2 + 2 * wp) (u6 : a + h = 2 * o + yy) (u7 : a = 1) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 = 0) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : m + 4 ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf96 {o g g1 zd wp m zz e2 th k kr loss R fw x sc : ℤ} (u0 : -6 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : fw = wp + (R - g1)) (u4 : g + zd ≤ wp) (u5 : g1 = 0) (u6 : k = 2 * kr) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 0) (u9 : m + 4 ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th = o + 2 * g) (u13 : x = e2 + wp) (u14 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf97 {o g g1 zd wp m zz e2 th k kr loss R fw x sc ep : ℤ} (u0 : -6 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ zd) (u3 : ep ≤ th - m) (u4 : fw = wp + (R - g1)) (u5 : g + zd ≤ wp) (u6 : g1 = 0) (u7 : k = 2 * kr) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th) (u10 : m + 4 ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th = o + 2 * g) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf98 {a h o g g1 zd wp m yy zz e2 th k kr loss R x sc : ℤ} (u0 : -6 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u1 : 0 ≤ wp) (u2 : 0 ≤ zd) (u3 : 2 ≤ h) (u4 : a + h = 2 * o + yy) (u5 : g + zd ≤ wp) (u6 : g1 = 0) (u7 : k = 2 * kr) (u8 : loss ≤ 2 * m - th) (u9 : m + 4 ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th - m - a = 2 * R) (u13 : th = o + 2 * g) (u14 : x = e2 + wp) (u15 : yy ≤ 1) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf99 {o g g1 zd wp m zz e2 th k kr loss R fw x sc ep : ℤ} (u0 : -6 + 1 ≤ 2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ m) (u3 : 0 ≤ zd) (u4 : 2 * ep ≤ k) (u5 : fw = wp + (R - g1)) (u6 : g1 = 0) (u7 : k = 2 * kr) (u8 : loss = -(o + 2 * fw)) (u9 : m + 4 ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf100 {a h o g1 yd wp m yy zz e2 k kr loss R fw x sc ep : ℤ} (u0 : -6 + 1 ≤ 2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ g1) (u3 : 0 ≤ m) (u4 : 0 ≤ yd) (u5 : 2 * ep ≤ k) (u6 : 2 ≤ h) (u7 : a + h = 2 * o + yy) (u8 : a = 1) (u9 : fw = wp + (R - g1)) (u10 : k = 2 * kr) (u11 : loss = -(o + 2 * fw)) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 0) : False := by
  omega

private theorem transportLeaf101 {a h o g1 wp m yy zz e2 th k kr loss R fw x sc ep : ℤ} (u0 : -6 + 1 ≤ 2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ wp) (u3 : 2 * ep ≤ k) (u4 : 2 ≤ h) (u5 : a + h = 2 * o + yy) (u6 : a = 1) (u7 : fw = wp + (R - g1)) (u8 : g1 = 0) (u9 : k = 2 * kr) (u10 : loss = -(o + 2 * fw)) (u11 : m + 4 ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th ≤ 2 * m) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf102 {o g g1 zd wp m zz e2 th k kr loss R fw x sc ep : ℤ} (u0 : -6 + 1 ≤ 2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ m) (u3 : 0 ≤ zd) (u4 : 2 * ep ≤ k) (u5 : fw = wp + (R - g1)) (u6 : g + zd ≤ wp) (u7 : g1 = 0) (u8 : k = 2 * kr) (u9 : loss = -(o + 2 * fw)) (u10 : m + 4 ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th = o + 2 * g) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf103 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc : ℤ} (u0 : -6 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 32 ≤ g1) (u5 : Vv = kr - 2 * x) (u6 : a = 1) (u7 : fw = wp + (R - g1)) (u8 : k = 2 * kr) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : m + 4 ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf104 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep : ℤ} (u0 : -6 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ zd) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 32 ≤ g1) (u5 : Vv = kr - 2 * x) (u6 : a = 1) (u7 : ep ≤ th - m) (u8 : fw = wp + (R - g1)) (u9 : k = 2 * kr) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : m + 4 ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf105 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc : ℤ} (u0 : -6 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ zd) (u2 : 18 ≤ a + zz + 4 * sc) (u3 : Vv = kr - 2 * x) (u4 : a = 1) (u5 : fw = wp + (R - g1)) (u6 : k = 2 * kr) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th) (u9 : m + 4 ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th - m - a = 2 * R) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf106 {a h o g1 zd wp yy zz e2 k kr loss R fw x Vv sc : ℤ} (u0 : -6 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ wp) (u2 : 0 ≤ zd) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 2 ≤ h) (u5 : 32 ≤ g1) (u6 : Vv = kr - 2 * x) (u7 : a + h = 2 * o + yy) (u8 : a = 1) (u9 : fw = wp + (R - g1)) (u10 : k = 2 * kr) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf107 {a o g g1 yd zd wp m zz e2 th k kr loss R fw x Vv sc ep : ℤ} (u0 : -6 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ o) (u3 : 0 ≤ wp) (u4 : 0 ≤ yd) (u5 : 0 ≤ zd) (u6 : 2 * ep ≤ k) (u7 : 32 ≤ g1) (u8 : Vv = kr - 2 * x) (u9 : a = 1) (u10 : ep ≤ a + 2 * R) (u11 : fw = wp + (R - g1)) (u12 : g1 + yd ≤ g + zd) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf108 {a h o g1 yd zd wp m yy zz e2 th k kr loss R fw x Vv sc ep : ℤ} (u0 : -6 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 2 * ep ≤ k) (u5 : 2 ≤ h) (u6 : 32 ≤ g1) (u7 : Vv = kr - 2 * x) (u8 : a + h = 2 * o + yy) (u9 : a = 1) (u10 : fw = wp + (R - g1)) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : m + 4 ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : wp = g1 + yd) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf109 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc : ℤ} (u0 : -6 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 32 ≤ g1) (u5 : Vv = kr - 2 * x) (u6 : a = 1) (u7 : fw = wp + (R - g1)) (u8 : g + zd ≤ wp) (u9 : k = 2 * kr) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : m + 4 ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf110 {a h o g g1 yd zd wp m yy zz e2 k kr loss R fw x Vv sc ep : ℤ} (u0 : -6 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ m) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 2 * ep ≤ k) (u6 : 2 ≤ h) (u7 : 32 ≤ g1) (u8 : Vv = kr - 2 * x) (u9 : a + h = 2 * o + yy) (u10 : a = 1) (u11 : ep ≤ a + 2 * R) (u12 : fw = wp + (R - g1)) (u13 : g + zd = g1 + yd) (u14 : g + zd ≤ wp) (u15 : k = 2 * kr) (u16 : loss = -(o + 2 * fw)) (u17 : o = 2 * e2 + zz) (u18 : sc = k + R - g1) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf111 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc : ℤ} (u0 : -6 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u1 : 0 ≤ zd) (u2 : 18 ≤ a + zz + 4 * sc) (u3 : Vv = kr - 2 * x) (u4 : a = 1) (u5 : fw = wp + (R - g1)) (u6 : g + zd ≤ wp) (u7 : k = 2 * kr) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th) (u10 : m + 4 ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf112 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc : ℤ} (u0 : -6 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u1 : 0 ≤ m) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 2 ≤ h) (u6 : a + h = 2 * o + yy) (u7 : a = 1) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : m + 4 ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf113 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc : ℤ} (u0 : -6 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 2 ≤ h) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th) (u10 : m + 4 ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th = o + 2 * g) (u14 : th ≤ 2 * m) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf114 {a h o g1 yd wp yy zz e2 k loss R fw x sc : ℤ} (u0 : -6 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u1 : 0 ≤ wp) (u2 : 0 ≤ yd) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 2 ≤ h) (u5 : a + h = 2 * o + yy) (u6 : a = 1) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 0) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : x = e2 + wp) (u13 : yy ≤ 1) (u14 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf115 {o g g1 yd zd wp m zz e2 th k loss x ep : ℤ} (u0 : -6 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ o) (u3 : 0 ≤ wp) (u4 : 0 ≤ yd) (u5 : 2 * ep ≤ k) (u6 : 32 ≤ g1) (u7 : ep ≤ th - m) (u8 : g1 + yd ≤ g + zd) (u9 : loss ≤ 2 * m - th) (u10 : o = 2 * e2 + zz) (u11 : th = o + 2 * g) (u12 : x = e2 + wp) (u13 : zd = 0) (u14 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf116 {a h o g1 yd wp m yy zz e2 th k loss R fw x sc ep : ℤ} (u0 : -6 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ yd) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 2 * ep ≤ k) (u5 : 2 ≤ h) (u6 : 32 ≤ g1) (u7 : a + h = 2 * o + yy) (u8 : a = 1) (u9 : fw = wp + (R - g1)) (u10 : loss = -(o + 2 * fw)) (u11 : m + 4 ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th - m - a = 2 * R) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf117 {a h o g1 yd P wp yy zz e2 k loss R fw x sc : ℤ} (u0 : -6 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u1 : 0 ≤ P) (u2 : 0 ≤ yd) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 2 ≤ h) (u5 : P = e2 + 2 * wp) (u6 : a + h = 2 * o + yy) (u7 : a = 1) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : x = e2 + wp) (u14 : yy ≤ 1) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf118 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc : ℤ} (u0 : -6 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 2 ≤ h) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g + zd ≤ wp) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : m + 4 ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th = o + 2 * g) (u15 : th ≤ 2 * m) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf119 {o g g1 zd wp m zz e2 th k kr loss R fw x sc : ℤ} (u0 : 0 ≤ m) (u1 : 0 ≤ zd) (u2 : 6 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u3 : fw = wp + (R - g1)) (u4 : g1 = 0) (u5 : k = 2 * kr) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 2) (u8 : m ≤ 2 * th) (u9 : o = 2 * e2 + zz) (u10 : sc = k + R - g1) (u11 : th = o + 2 * g) (u12 : wp = g + zd) (u13 : x = e2 + wp) (u14 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf120 {o g g1 zd wp m zz e2 th k kr loss R fw x sc ep : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 6 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u3 : ep ≤ th - m) (u4 : fw = wp + (R - g1)) (u5 : g1 = 0) (u6 : k = 2 * kr) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th + 2) (u9 : m ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf121 {a h o g g1 zd wp m yy zz e2 th k kr loss R x sc : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ g) (u2 : 0 ≤ zd) (u3 : 6 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u4 : a + h = 2 * o + yy) (u5 : g1 = 0) (u6 : k = 2 * kr) (u7 : loss ≤ 2 * m - th + 2) (u8 : m ≤ 2 * th) (u9 : o = 2 * e2 + zz) (u10 : sc = k + R - g1) (u11 : th - m - 1 - a = 2 * R) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : yy ≤ 1) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf122 {a h o g1 P wp yy zz e2 k kr loss R fw x sc : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ P) (u2 : 0 ≤ a) (u3 : 6 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u4 : P = e2 + 2 * wp) (u5 : a + h = 2 * o + yy) (u6 : fw = wp + (R - g1)) (u7 : g1 = 0) (u8 : k = 2 * kr) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : x = e2 + wp) (u14 : yy ≤ 1) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf123 {a h o g1 P wp m yy zz e2 th k kr loss R x sc ep : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 6 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u5 : P = e2 + 2 * wp) (u6 : a + h = 2 * o + yy) (u7 : ep - 1 ≤ a + 2 * R) (u8 : ep ≤ th - m) (u9 : g1 = 0) (u10 : k = 2 * kr) (u11 : loss ≤ 2 * m - th + 2) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : x = e2 + wp) (u15 : yy ≤ 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf124 {a h o g g1 P wp m yy zz e2 th k kr loss R fw x sc pb : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ P) (u2 : 0 ≤ a) (u3 : 6 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u4 : P = e2 + 2 * wp) (u5 : a + h = 2 * o + yy) (u6 : fw = wp + (R - g1)) (u7 : g - 1 - R - pb ≤ P) (u8 : g1 = 0) (u9 : k = 2 * kr) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : pb = 0) (u14 : sc = k + R - g1) (u15 : th - m - 1 - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf125 {a h o g g1 P wp m yy zz e2 th k kr loss R fw x sc ep pb : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 2 * pb - (th - ep - h - 1) = 0) (u5 : 6 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g - 1 - R - pb ≤ P) (u10 : g1 = 0) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf126 {a h o g g1 P wp m yy zz e2 th k kr loss R fw x sc ep pb : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 2 * pb - (th - ep - h - 1) = 1) (u5 : 6 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g - 1 - R - pb ≤ P) (u10 : g1 = 0) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf127 {a h o g g1 zd P wp m yy zz e2 th k kr loss R fw x sc : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ P) (u2 : 0 ≤ g) (u3 : 0 ≤ zd) (u4 : 6 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u5 : P = e2 + 2 * wp) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g + zd ≤ wp) (u9 : g1 = 0) (u10 : k = 2 * kr) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - 1 - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf128 {o g1 P wp m zz e2 k kr loss R fw x sc ep : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ m) (u4 : 2 * ep - 2 ≤ k) (u5 : 6 + 1 ≤ 2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc + 2 * zz) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : g1 = 0) (u9 : k = 2 * kr) (u10 : loss = -(o + 2 * fw)) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : x = e2 + wp) (u14 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf129 {a o g1 zd P wp m zz e2 k kr loss R fw x Vv sc ep : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ m) (u5 : 0 ≤ zd) (u6 : 2 * ep - 2 ≤ k) (u7 : 32 ≤ g1) (u8 : 6 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u9 : P = e2 + 2 * wp) (u10 : Vv = kr - 2 * x) (u11 : fw = wp + (R - g1)) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf130 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ g) (u4 : 0 ≤ zd) (u5 : 2 * ep - 2 ≤ k) (u6 : 32 ≤ g1) (u7 : 6 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u8 : Vv = kr - 2 * x) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf131 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc : ℤ} (u0 : -10 ≤ a + zz + 4 * sc) (u1 : 0 ≤ a) (u2 : 0 ≤ zd) (u3 : 6 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u4 : Vv = kr - 2 * x) (u5 : fw = wp + (R - g1)) (u6 : k = 2 * kr) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th + 2) (u9 : m ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th - m - 1 - a = 2 * R) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  omega

private theorem transportLeaf132 {a o g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ zd) (u5 : 2 * ep - 2 ≤ k) (u6 : 32 ≤ g1) (u7 : 6 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u8 : P = e2 + 2 * wp) (u9 : Vv = kr - 2 * x) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf133 {a o g1 yd zd wp m zz e2 th k kr loss R fw x Vv sc ep : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 2 * ep - 2 ≤ k) (u5 : 32 ≤ g1) (u6 : 6 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u7 : Vv = kr - 2 * x) (u8 : fw = wp + (R - g1)) (u9 : k = 2 * kr) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th - m - 1 - a = 2 * R) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf134 {a o g g1 zd wp zz e2 k kr loss R fw x Vv sc : ℤ} (u0 : -1 ≤ o) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ a) (u3 : 0 ≤ g) (u4 : 0 ≤ zd) (u5 : 32 ≤ g1) (u6 : 6 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u7 : Vv = kr - 2 * x) (u8 : fw = wp + (R - g1)) (u9 : g + zd ≤ wp) (u10 : k = 2 * kr) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf135 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ g) (u4 : 0 ≤ zd) (u5 : 2 * ep - 2 ≤ k) (u6 : 32 ≤ g1) (u7 : 6 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u8 : Vv = kr - 2 * x) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g + zd ≤ wp) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf136 {a o g g1 yd zd wp m zz e2 th k kr loss R fw x Vv sc ep : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 2 * ep - 2 ≤ k) (u5 : 32 ≤ g1) (u6 : 6 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u7 : Vv = kr - 2 * x) (u8 : fw = wp + (R - g1)) (u9 : g + zd = g1 + yd) (u10 : g + zd ≤ wp) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - 1 - a = 2 * R) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf137 {a h o g yd zd wp m yy zz e2 th k loss x ep : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ m) (u4 : 0 ≤ yd) (u5 : 0 ≤ zd) (u6 : 2 * ep - 2 ≤ k) (u7 : 2 * m ≤ th) (u8 : 6 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u9 : a + h = 2 * o + yy) (u10 : loss ≤ 2) (u11 : o = 2 * e2 + zz) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : yy ≤ 1) (u16 : zz = 1) : False := by
  omega

private theorem transportLeaf138 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ a) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 6 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th + 2) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th = o + 2 * g) (u14 : th ≤ 2 * m) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  omega

private theorem transportLeaf139 {a h o g1 yd wp m yy zz e2 k loss x ep : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ m) (u4 : 0 ≤ yd) (u5 : 2 * ep - 2 ≤ k) (u6 : 32 ≤ g1) (u7 : 6 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u8 : a + h = 2 * o + yy) (u9 : loss ≤ 2) (u10 : o = 2 * e2 + zz) (u11 : wp = g1 + yd) (u12 : x = e2 + wp) (u13 : yy ≤ 1) (u14 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf140 {a h o g1 yd wp m yy zz e2 th k loss x ep : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ yd) (u4 : 2 * ep - 2 ≤ k) (u5 : 32 ≤ g1) (u6 : 6 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ th - m) (u9 : loss ≤ 2 * m - th + 2) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : wp = g1 + yd) (u13 : x = e2 + wp) (u14 : yy ≤ 1) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf141 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ yd) (u4 : 2 * ep - 2 ≤ k) (u5 : 32 ≤ g1) (u6 : 6 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th + 2) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th - m - 1 - a = 2 * R) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf142 {a h o g g1 yd zd wp yy zz e2 k loss R fw x sc : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ a) (u3 : 0 ≤ yd) (u4 : 32 ≤ g1) (u5 : 6 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g + zd = g1 + yd) (u9 : g + zd ≤ wp) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : x = e2 + wp) (u15 : yy ≤ 1) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf143 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : -10 ≤ a + zz + 4 * sc) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 32 ≤ g1) (u6 : 6 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g + zd = g1 + yd) (u10 : g + zd ≤ wp) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th + 2) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf144 {o g g1 zd wp m zz e2 th k kr loss R fw x sc : ℤ} (u0 : 0 ≤ m) (u1 : 0 ≤ zd) (u2 : 8 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u3 : fw = wp + (R - g1)) (u4 : g1 = 0) (u5 : k = 2 * kr) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 2) (u8 : m ≤ 2 * th) (u9 : o = 2 * e2 + zz) (u10 : sc = k + R - g1) (u11 : th = o + 2 * g) (u12 : wp = g + zd) (u13 : x = e2 + wp) (u14 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf145 {o g g1 zd wp m zz e2 th k kr loss R fw x sc ep : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 8 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u3 : ep ≤ th - m) (u4 : fw = wp + (R - g1)) (u5 : g1 = 0) (u6 : k = 2 * kr) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th + 2) (u9 : m ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf146 {a h o g g1 zd wp m yy zz e2 th k kr loss R x sc : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ g) (u2 : 0 ≤ zd) (u3 : 8 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u4 : a + h = 2 * o + yy) (u5 : g1 = 0) (u6 : k = 2 * kr) (u7 : loss ≤ 2 * m - th + 2) (u8 : m ≤ 2 * th) (u9 : o = 2 * e2 + zz) (u10 : sc = k + R - g1) (u11 : th - m - 1 - a = 2 * R) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : yy ≤ 1) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf147 {o g1 P wp zz e2 k kr loss R fw x sc : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ P) (u2 : 8 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u3 : P = e2 + 2 * wp) (u4 : fw = wp + (R - g1)) (u5 : g1 = 0) (u6 : k = 2 * kr) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2) (u9 : o = 2 * e2 + zz) (u10 : sc = k + R - g1) (u11 : x = e2 + wp) (u12 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12]

private theorem transportLeaf148 {a h o g1 P wp m yy zz e2 th k kr loss R x sc ep : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ P) (u4 : 8 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u5 : P = e2 + 2 * wp) (u6 : a + h = 2 * o + yy) (u7 : ep - 1 ≤ a + 2 * R) (u8 : ep ≤ th - m) (u9 : g1 = 0) (u10 : k = 2 * kr) (u11 : loss ≤ 2 * m - th + 2) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : x = e2 + wp) (u15 : yy ≤ 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf149 {a h o g g1 P wp m yy zz e2 th k kr loss R fw x sc pb : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ P) (u2 : 0 ≤ a) (u3 : 8 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u4 : P = e2 + 2 * wp) (u5 : a + h = 2 * o + yy) (u6 : fw = wp + (R - g1)) (u7 : g - 1 - R - pb ≤ P) (u8 : g1 = 0) (u9 : k = 2 * kr) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : pb = 0) (u14 : sc = k + R - g1) (u15 : th - m - 1 - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf150 {a h o g g1 P wp m yy zz e2 th k kr loss R fw x sc ep pb : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 2 * pb - (th - ep - h - 1) = 0) (u5 : 8 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g - 1 - R - pb ≤ P) (u10 : g1 = 0) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf151 {a h o g g1 P wp m yy zz e2 th k kr loss R fw x sc ep pb : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 2 * pb - (th - ep - h - 1) = 1) (u5 : 8 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g - 1 - R - pb ≤ P) (u10 : g1 = 0) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf152 {a h o g1 P wp yy zz e2 k kr loss R fw x sc : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ P) (u2 : 0 ≤ a) (u3 : 8 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u4 : P = e2 + 2 * wp) (u5 : a + h = 2 * o + yy) (u6 : fw = wp + (R - g1)) (u7 : g1 = 0) (u8 : k = 2 * kr) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : x = e2 + wp) (u14 : yy ≤ 1) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf153 {o g g1 zd wp m zz e2 th k kr loss R fw x sc ep : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 8 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u3 : ep ≤ th - m) (u4 : fw = wp + (R - g1)) (u5 : g + zd ≤ wp) (u6 : g1 = 0) (u7 : k = 2 * kr) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th + 2) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th = o + 2 * g) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf154 {a h o g g1 zd wp m yy zz e2 th k kr loss R fw x sc : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ a) (u2 : 0 ≤ g) (u3 : 0 ≤ zd) (u4 : 8 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz) (u5 : a + h = 2 * o + yy) (u6 : fw = wp + (R - g1)) (u7 : g + zd ≤ wp) (u8 : g1 = 0) (u9 : k = 2 * kr) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th - m - 1 - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf155 {o g1 P wp m zz e2 k kr loss R fw x sc ep : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ m) (u4 : 2 * ep - 2 ≤ k) (u5 : 8 + 1 ≤ 2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc + 2 * zz) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : g1 = 0) (u9 : k = 2 * kr) (u10 : loss = -(o + 2 * fw)) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : x = e2 + wp) (u14 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf156 {a o g1 zd P wp m zz e2 k kr loss R fw x Vv sc ep : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ m) (u5 : 0 ≤ zd) (u6 : 2 * ep - 2 ≤ k) (u7 : 32 ≤ g1) (u8 : 8 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u9 : P = e2 + 2 * wp) (u10 : Vv = kr - 2 * x) (u11 : fw = wp + (R - g1)) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf157 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep : ℤ} (u0 : -11 ≤ a + zz + 4 * sc) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ zd) (u4 : 32 ≤ g1) (u5 : 8 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u6 : Vv = kr - 2 * x) (u7 : ep ≤ th - m) (u8 : fw = wp + (R - g1)) (u9 : k = 2 * kr) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th + 2) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf158 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc : ℤ} (u0 : -11 ≤ a + zz + 4 * sc) (u1 : 0 ≤ a) (u2 : 0 ≤ zd) (u3 : 8 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u4 : Vv = kr - 2 * x) (u5 : fw = wp + (R - g1)) (u6 : k = 2 * kr) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th + 2) (u9 : m ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th - m - 1 - a = 2 * R) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf159 {a o g1 yd zd wp m zz e2 k kr loss R fw x Vv sc ep : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ m) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 2 * ep - 2 ≤ k) (u6 : 32 ≤ g1) (u7 : 8 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u8 : Vv = kr - 2 * x) (u9 : ep - 1 ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf160 {a o g1 yd zd wp m zz e2 th k kr loss R fw x Vv sc ep : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 2 * ep - 2 ≤ k) (u5 : 32 ≤ g1) (u6 : 8 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u7 : Vv = kr - 2 * x) (u8 : fw = wp + (R - g1)) (u9 : k = 2 * kr) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th - m - 1 - a = 2 * R) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf161 {a o g1 zd P wp zz e2 k kr loss R fw x Vv sc : ℤ} (u0 : -1 ≤ o) (u1 : -11 ≤ a + zz + 4 * sc) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ zd) (u5 : 32 ≤ g1) (u6 : 8 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u7 : P = e2 + 2 * wp) (u8 : Vv = kr - 2 * x) (u9 : fw = wp + (R - g1)) (u10 : k = 2 * kr) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf162 {a o g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ zd) (u5 : 2 * ep - 2 ≤ k) (u6 : 32 ≤ g1) (u7 : 8 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u8 : P = e2 + 2 * wp) (u9 : Vv = kr - 2 * x) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf163 {a o g g1 yd zd wp m zz e2 th k kr loss R fw x Vv sc ep : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 2 * ep - 2 ≤ k) (u5 : 32 ≤ g1) (u6 : 8 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz) (u7 : Vv = kr - 2 * x) (u8 : fw = wp + (R - g1)) (u9 : g + zd = g1 + yd) (u10 : g + zd ≤ wp) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - 1 - a = 2 * R) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf164 {a h o yd P wp m yy zz e2 k loss x ep : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ m) (u5 : 0 ≤ yd) (u6 : 2 * ep - 2 ≤ k) (u7 : 8 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : loss ≤ 2) (u11 : o = 2 * e2 + zz) (u12 : x = e2 + wp) (u13 : yy ≤ 1) (u14 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf165 {a h o g yd zd P wp m yy zz e2 th k loss x ep : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ yd) (u5 : 0 ≤ zd) (u6 : 2 * ep - 2 ≤ k) (u7 : 8 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : loss ≤ 2 * m - th + 2) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf166 {a h o yd P wp m yy zz e2 th k loss x ep : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ yd) (u5 : 2 * ep - 2 ≤ k) (u6 : 8 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ th - m) (u10 : loss ≤ 2 * m - th + 2) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : x = e2 + wp) (u14 : yy ≤ 1) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf167 {a h o g g1 yd zd P wp m yy zz e2 th k loss R fw x ep : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ yd) (u5 : 2 * ep - 2 ≤ k) (u6 : 8 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g1 + yd ≤ g + zd) (u11 : loss = -(o + 2 * fw)) (u12 : o = 2 * e2 + zz) (u13 : th - m - 1 - a = 2 * R) (u14 : th = o + 2 * g) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zd = 0) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf168 {a h o g yd zd P wp m yy zz e2 th k loss x ep : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ yd) (u5 : 0 ≤ zd) (u6 : 2 * ep - 2 ≤ k) (u7 : 8 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : g + zd ≤ wp) (u11 : loss ≤ 2 * m - th + 2) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th = o + 2 * g) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem logTight6413_exterior_away_plus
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
    (hg1 : g1 = 0) (hzz_sp : zz = 0 ∨ zz = 1) :
    2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz ≤ 0 := by
  by_contra! bad
  have badI : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf0 badI hep0 hP hh hm ho hcf hff hpe0x1 hg1 hdeq hsc0x1 hsf hSeq hDeq hyy1
      · exact transportLeaf1 badI hP hh ho hsc0x0 hcf hff hg1 hdeq hsc0x1 hmcap hsf hSeq hpe1x0 hDeq hyy1
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf2 badI hep0 hP hh ho hcf hff hpe0x1 hpe0x0 hg1 hdeq hsc1x1 hsf hSeq hwr hDeq hyy1
      · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
        · exact transportLeaf3 badI hP hg ho hzd hcf hpeq hmp hg1 hdeq hloss hsf hpb0x1 hSeq hcr0x0 hDeq
        · exact transportLeaf4 badI hep0 hP ha hh ho hpb1x1 hcf hmp hg1 hdeq hsc1x1 hsf hSeq hpe1x0 hwr hDeq
        · exact transportLeaf5 badI hep0 hP hg hh hpb2x0 hzd hpb2x1 hcf hff hpeq hmp hg1 hdeq hloss hsf hSeq hpe1x0 hwr hcr0x0 hDeq hyy1
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf0 badI hep0 hP hh hm ho hcf hff hpe0x1 hg1 hdeq hsc0x1 hsf hSeq hDeq hyy1
      · exact transportLeaf6 badI hP hg hh ho hsc0x0 hcf hff hg1 hdeq hsc0x1 hsf hSeq hpe1x0 hwr hDeq hyy1
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf7 badI hep0 hP hh ho hcf hff hpe0x1 hpe0x0 hg1 hdeq hloss hsc1x1 hsf hSeq hDeq hyy1
      · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
        · exact transportLeaf8 badI hP hg ho hyd hcf hpeq hmp hg1 hdeq hloss hsf hpb0x1 hSeq hcr1x0 hDeq
        · exact transportLeaf9 badI hep0 ha hg hh ho hyd hpb1x1 hcf hpeq hmp hg1 hdeq hloss hsf hSeq hpe1x0 hwr hsc1x0 hcr1x0 hDeq
        · exact transportLeaf10 badI hep0 hP hh ho hpb2x0 hyd hpb2x1 hcf hff hpeq hmp hg1 hdeq hloss hsf hSeq hpe1x0 hwr hcr1x0 hDeq hyy1
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf11 badI hep0 hP ha hh hm hcf hff hpe0x1 hg1 hdeq hsc0x1 hsf hSeq hDeq hyy1
      · exact transportLeaf1 badI hP hh ho hsc0x0 hcf hff hg1 hdeq hsc0x1 hmcap hsf hSeq hpe1x0 hDeq hyy1
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf7 badI hep0 hP hh ho hcf hff hpe0x1 hpe0x0 hg1 hdeq hloss hsc1x1 hsf hSeq hDeq hyy1
      · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
        · exact transportLeaf12 badI hP ho hyd hcf hpeq hcr2x0 hcr2x1 hmp hg1 hdeq hloss hmcap hsf hpb0x1 hSeq hwr hsc1x0 hDeq
        · exact transportLeaf4 badI hep0 hP ha hh ho hpb1x1 hcf hmp hg1 hdeq hsc1x1 hsf hSeq hpe1x0 hwr hDeq
        · exact transportLeaf13 badI hep0 hP hg hh hpb2x0 hzd hpb2x1 hcf hff hpeq hcr2x1 hmp hg1 hdeq hloss hsf hSeq hpe1x0 hwr hDeq hyy1

private theorem logTight6413_exterior_away_minus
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
    (hg1 : g1 = 0) (hzz_sp : zz = 0 ∨ zz = 1) :
    2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc + 2 * zz ≤ 0 := by
  by_contra! bad
  have badI : 0 + 1 ≤ 2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc + 2 * zz := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf15 badI hep0 hP hm ho hdl hcf hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp1x0
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf15 badI hep0 hP hm ho hdl hcf hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp1x0
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf15 badI hep0 hP hm ho hdl hcf hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp1x0
      · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf15 badI hep0 hP hm ho hdl hcf hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp1x0
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf15 badI hep0 hP hm ho hdl hcf hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp1x0
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf15 badI hep0 hP hm ho hdl hcf hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp1x0
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf15 badI hep0 hP hm ho hdl hcf hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp1x0
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf15 badI hep0 hP hm ho hdl hcf hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp1x0
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf15 badI hep0 hP hm ho hdl hcf hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp1x0
      · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf15 badI hep0 hP hm ho hdl hcf hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp1x0
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf15 badI hep0 hP hm ho hdl hcf hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp1x0
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf15 badI hep0 hP hm ho hdl hcf hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp1x0
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf15 badI hep0 hP hm ho hdl hcf hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp1x0
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf15 badI hep0 hP hm ho hdl hcf hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp1x0
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf15 badI hep0 hP hm ho hdl hcf hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp1x0
      · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf15 badI hep0 hP hm ho hdl hcf hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp1x0
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf15 badI hep0 hP hm ho hdl hcf hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp1x0
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf15 badI hep0 hP hm ho hdl hcf hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp1x0
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf15 badI hep0 hP hm ho hdl hcf hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp1x0
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf15 badI hep0 hP hm ho hdl hcf hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp1x0
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf15 badI hep0 hP hm ho hdl hcf hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp1x0
      · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf15 badI hep0 hP hm ho hdl hcf hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp1x0
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf15 badI hep0 hP hm ho hdl hcf hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp1x0
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf16 badI hep0 hP hh ho hpb2x0 hdl hcf hpeq hg1 hdeq hloss hsf hSeq hsc1x0 hDeq hzz_sp1x0
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf15 badI hep0 hP hm ho hdl hcf hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp1x0
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf17 badI hep0 hm hzd hdl hsc0x0 hpeq hcr2x1 hg1 hdeq hloss hsf hSeq hwr hDeq hzz_sp1x0
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf17 badI hep0 hm hzd hdl hsc0x0 hpeq hcr2x1 hg1 hdeq hloss hsf hSeq hwr hDeq hzz_sp1x0
      · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf18 badI hep0 hm hzd hdl hpeq hcr2x1 hg1 hdeq hloss hmcap hsf hSeq hwr hDeq hzz_sp1x0
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf15 badI hep0 hP hm ho hdl hcf hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp1x0
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf15 badI hep0 hP hm ho hdl hcf hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp1x0
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf19 badI hep0 hP ho hdl hcf hpeq hg1 hdeq hloss hmcap hsf hSeq hsc1x0 hDeq hzz_sp1x0
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf19 badI hep0 hP ho hdl hcf hpeq hg1 hdeq hloss hmcap hsf hSeq hsc1x0 hDeq hzz_sp1x0
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf19 badI hep0 hP ho hdl hcf hpeq hg1 hdeq hloss hmcap hsf hSeq hsc1x0 hDeq hzz_sp1x0
      · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf19 badI hep0 hP ho hdl hcf hpeq hg1 hdeq hloss hmcap hsf hSeq hsc1x0 hDeq hzz_sp1x0
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf15 badI hep0 hP hm ho hdl hcf hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp1x0
        · rcases hzz_sp with hzz_sp0x0 | hzz_sp1x0
          · exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp0x0
          · exact transportLeaf15 badI hep0 hP hm ho hdl hcf hpeq hg1 hdeq hloss hsf hSeq hDeq hzz_sp1x0

private theorem logTight6413_exterior_near_first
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
    (hg1 : 32 ≤ g1) (hzd0 : zd = 0) (hzz : zz = 0) :
    -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz ≤ 0 := by
  by_contra! bad
  have badI : 0 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf20 badI hep0 ha hg hm ho hzd hdl hg1 hVeq hpeq hdeq hloss hsc0x1 hsf hSeq hcr0x0 hDeq hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf21 badI hep0 ha hg ho hzd hdl hg1 hVeq hpe0x0 hpeq hdeq hloss hsc1x1 hsf hSeq hcr0x0 hDeq hzz
      · exact transportLeaf22 badI hep0 ha hzd hdl hVeq hdeq hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf23 badI hep0 ha hm ho hyd hzd hdl hg1 hVeq hpeq hdeq hloss hsc0x1 hsf hSeq hcr1x0 hDeq hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf24 badI hep0 hm ho hyd hzd hdl hg1 hVeq hpe0x1 hpeq hdeq hloss hsf hSeq hcr1x0 hDeq hzz
      · exact transportLeaf25 badI hep0 ho hyd hzd hdl hg1 hVeq hpeq hdeq hloss hmcap hsf hSeq hpe1x0 hcr1x0 hDeq hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf26 badI hep0 ha hm ho hwp hzd hdl hg1 hVeq hpeq hdeq hloss hsc0x1 hsf hSeq hDeq hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf27 badI hep0 hm ho hyd hzd hdl hg1 hVeq hpe0x1 hpeq hcr2x0 hcr2x1 hdeq hloss hsf hSeq hDeq hzz
      · exact transportLeaf28 badI hep0 ho hyd hzd hdl hg1 hVeq hpeq hcr2x0 hcr2x1 hdeq hloss hmcap hsf hSeq hpe1x0 hDeq hzz

private theorem logTight6413_exterior_near_second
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
    (hg1 : 32 ≤ g1) (hzd0 : zd = 0) (hzz : zz = 0) :
    -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz ≤ 0 := by
  by_contra! bad
  have badI : 0 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf29 badI hep0 hg hm ho hyd hzd hdl hsc0x1 hsf hcr0x0 hDeq hzz
    · exact transportLeaf30 badI hep0 hg ho hyd hzd hdl hsc1x1 hmcap hsf hwr hcr0x0 hDeq hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf31 badI hep0 hm ho hwp hyd hdl hsc0x1 hsf hDeq hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf32 badI hep0 ho hwp hyd hdl hpe0x0 hsc1x1 hmcap hsf hDeq hzz
      · exact transportLeaf33 badI hep0 hh ho hyd hdl hg1 hff hpeq hcr1x1 hloss hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hzd0 hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf34 badI hep0 hP hm ho hyd hdl hcf hsc0x1 hsf hDeq hzz
    · exact transportLeaf35 badI hep0 hg ho hyd hzd hdl hcr2x1 hsc1x1 hmcap hsf hwr hDeq hzz

private theorem logTight6413_high_away_plus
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
    (hres : 0 ≤ a + zz + 4 * sc) (hg1 : g1 = 0) (hzz : zz = 0) :
    2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz ≤ 0 := by
  by_contra! bad
  have badI : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf36 badI hg ho hzd hpeq hg1 hdeq hloss hsc0x1 hsf hSeq hcr0x0 hDeq hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf37 badI hep0 hg ho hzd hpe0x0 hpeq hg1 hdeq hloss hsc1x1 hsf hSeq hwr hcr0x0 hDeq hzz
      · exact transportLeaf38 badI hzd ha hpeq hg1 hdeq hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf39 badI ho hwp hpeq hg1 hdeq hloss hsc0x1 hsf hSeq hDeq hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf40 badI hep0 ho hwp ha hpe0x1 hpe0x0 hg1 hdeq hsc1x1 hsf hSeq hDeq hzz
      · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
        · exact transportLeaf41 badI ho hwp hcf ha hpeq hmp hg1 hdeq hloss hmcap hsf hpb0x1 hSeq hpe1x0 hwr hDeq hzz
        · exact transportLeaf42 badI hep0 hh ho hwp hpb1x1 hcf ha hpeq hmp hg1 hdeq hloss hmcap hsf hSeq hpe1x0 hwr hDeq hzz
        · exact transportLeaf43 badI hep0 hP ho hyy0 hpb2x1 hcf hff ha hpeq hmp hg1 hdeq hloss hmcap hsf hSeq hpe1x0 hwr hDeq hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf44 badI hP ho hcf hpeq hg1 hdeq hloss hsc0x1 hsf hSeq hDeq hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf45 badI hep0 hP ho hzd hcf hpe0x0 hpeq hcr2x1 hg1 hdeq hloss hsc1x1 hsf hSeq hwr hDeq hzz
      · exact transportLeaf46 badI hzd ha hpeq hcr2x1 hg1 hdeq hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hDeq hzz

private theorem logTight6413_high_away_minus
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
    (hres : 0 ≤ a + zz + 4 * sc) (hg1 : g1 = 0) (hzz : zz = 0) :
    2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc + 2 * zz ≤ 0 := by
  by_contra! bad
  have badI : 0 + 1 ≤ 2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc + 2 * zz := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz

private theorem logTight6413_high_near_first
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
    (hres : 0 ≤ a + zz + 4 * sc) (hg1 : 32 ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz ≤ 0 := by
  by_contra! bad
  have badI : 0 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf47 badI hP hres ho hzd hg1 hcf hVeq ha hpeq hdeq hloss hsc0x1 hsf hSeq hDeq hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf48 badI hep0 hP ho hzd hdl hg1 hcf hVeq ha hpe0x0 hpeq hdeq hloss hsc1x1 hsf hSeq hDeq hzz
      · exact transportLeaf49 badI hep0 hzd hdl hVeq ha hdeq hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf50 badI hres ho hyd hzd hg1 hVeq ha hpeq hdeq hloss hsc0x1 hsf hSeq hcr1x0 hDeq hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf51 badI hep0 hm ho hyd hzd hdl hg1 hVeq hpe0x1 hpeq hdeq hloss hsf hSeq hcr1x0 hDeq hzz
      · exact transportLeaf52 badI hep0 ho hyd hzd hdl hg1 hVeq hpeq hdeq hloss hmcap hsf hSeq hpe1x0 hcr1x0 hDeq hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf47 badI hP hres ho hzd hg1 hcf hVeq ha hpeq hdeq hloss hsc0x1 hsf hSeq hDeq hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf53 badI hep0 hm ho hyd hzd hdl hg1 hVeq hpe0x1 hpeq hcr2x0 hcr2x1 hdeq hloss hsf hSeq hDeq hzz
      · exact transportLeaf54 badI hep0 ho hyd hzd hdl hg1 hVeq hpeq hcr2x0 hcr2x1 hdeq hloss hmcap hsf hSeq hpe1x0 hDeq hzz

private theorem logTight6413_high_near_second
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
    (hres : 0 ≤ a + zz + 4 * sc) (hg1 : 32 ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz ≤ 0 := by
  by_contra! bad
  have badI : 0 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf55 badI hres hm ho hyd hzd hsc0x0 ha hpeq hloss hsc0x1 hsf hSeq hwr hcr0x0 hDeq hzz
    · exact transportLeaf56 badI hep0 hP ho hyd hdl hcf hsc1x1 hmcap hsf hwr hcr0x0 hDeq hzd0 hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf57 badI hep0 hm ho hyd hdl hg1 hsc0x1 hsf hcr1x0 hDeq hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf58 badI hep0 ho hyd hdl hg1 hpe0x0 hsc1x1 hmcap hsf hcr1x0 hDeq hzz
      · exact transportLeaf59 badI hep0 ho hyd hdl hg1 ha hpeq hloss hsc1x1 hmcap hsf hpe1x0 hcr1x0 hDeq hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf60 badI hep0 hm ho hyd hdl hg1 hcr2x0 hcr2x1 hsc0x1 hsf hDeq hzz
    · exact transportLeaf61 badI hep0 ho hyd hzd hdl hg1 hcr2x0 hcr2x1 hsc1x1 hmcap hsf hwr hDeq hzz

private theorem logTight6413_exception_away_plus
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
    (hres : 0 ≤ a + zz + 4 * sc) (hg1 : g1 = 0) (hzz : zz = 0) :
    2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz ≤ 0 := by
  by_contra! bad
  have badI : 0 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf36 badI hg ho hzd hpeq hg1 hdeq hloss hsc0x1 hsf hSeq hcr0x0 hDeq hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf37 badI hep0 hg ho hzd hpe0x0 hpeq hg1 hdeq hloss hsc1x1 hsf hSeq hwr hcr0x0 hDeq hzz
      · exact transportLeaf62 badI hg hh hzd hff hg1 hdeq hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hyy1 hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf39 badI ho hwp hpeq hg1 hdeq hloss hsc0x1 hsf hSeq hDeq hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf63 badI hep0 hg1_0 hh hyd ha hff hpe0x1 hpe0x0 hdeq hsc1x1 hsf hSeq hwr hcr1x0 hDeq hyy1 hzz
      · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
        · exact transportLeaf64 badI hg ho ha hcf hmp hg1 hdeq hsc1x1 hsf hpb0x1 hSeq hpe1x0 hwr hDeq
        · exact transportLeaf65 badI hep0 hP hh ho ha hpb1x1 hcf hmp hg1 hdeq hsc1x1 hsf hSeq hpe1x0 hwr hDeq
        · exact transportLeaf66 badI hep0 hh hm ho hyd hpb2x1 hcf hpeq hmp hdeq hloss hsf hSeq hwr hcr1x0 hDeq hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf67 badI hg ho hzd hpeq hcr2x1 hg1 hdeq hloss hsc0x1 hsf hSeq hDeq hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf68 badI hep0 hzd hpe0x0 hpeq hcr2x1 hg1 hdeq hloss hsc1x1 hmcap hsf hSeq hwr hDeq hzz
      · exact transportLeaf69 badI hg hh hzd hff hcr2x1 hg1 hdeq hsc1x1 hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hzz

private theorem logTight6413_exception_away_minus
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
    (hres : 0 ≤ a + zz + 4 * sc) (hg1 : g1 = 0) (hzz : zz = 0) :
    2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc + 2 * zz ≤ 0 := by
  by_contra! bad
  have badI : 0 + 1 ≤ 2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc + 2 * zz := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  exact transportLeaf14 badI hep0 hm ho hwp hdl hpeq hg1 hdeq hloss hsf hSeq hDeq hzz

private theorem logTight6413_exception_near_first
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
    (hres : 0 ≤ a + zz + 4 * sc) (hg1 : 32 ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz ≤ 0 := by
  by_contra! bad
  have badI : 0 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf70 badI hep0 hP hm ho hzd ha hdl hg1 hcf hVeq hpeq hdeq hloss hsc0x1 hsf hSeq hDeq hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf71 badI hep0 hP hres ho hzd ha hdl hg1 hcf hVeq hpe0x1 hpe0x0 hdeq hsc1x1 hsf hSeq hDeq hzz
      · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
        · exact transportLeaf72 badI hep0 hzd ha hdl hcf hVeq hmp hdeq hsc1x1 hmcap hsf hpb0x1 hSeq hwr hDeq hzz
        · exact transportLeaf73 badI hep0 hh hzd ha hdl hpb1x1 hcf hVeq hmp hdeq hsc1x1 hmcap hsf hSeq hwr hDeq hzz
        · exact transportLeaf74 badI hep0 hh hzd ha hdl hpb2x1 hcf hVeq hmp hdeq hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf75 badI hres hh hyd hzd ha hg1 hVeq hff hpeq hdeq hloss hsc0x1 hsf hSeq hcr1x0 hDeq hyy1 hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf76 badI hep0 hh hyd hzd ha hdl hg1 hVeq hff hpe0x0 hpeq hdeq hloss hsc1x1 hsf hSeq hcr1x0 hDeq hyy1 hzz
      · exact transportLeaf77 badI hep0 hh hyd hzd ha hdl hg1 hVeq hff hpeq hdeq hloss hmcap hsf hSeq hpe1x0 hcr1x0 hDeq hyy1 hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf78 badI hep0 hP hh hm hzd ha hdl hg1 hcf hVeq hff hpeq hdeq hloss hsc0x1 hsf hSeq hDeq hyy1 hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf79 badI hep0 hP hh hzd ha hdl hg1 hcf hVeq hff hpe0x0 hpeq hdeq hloss hsc1x1 hsf hSeq hDeq hyy1 hzz
      · exact transportLeaf80 badI hep0 hh hyd hzd ha hdl hg1 hVeq hff hpeq hcr2x0 hcr2x1 hdeq hloss hmcap hsf hSeq hpe1x0 hDeq hyy1 hzz

private theorem logTight6413_exception_near_second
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
    (hres : 0 ≤ a + zz + 4 * sc) (hg1 : 32 ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz ≤ 0 := by
  by_contra! bad
  have badI : 0 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf81 badI hep0 hP hh hm hyd ha hdl hcf hff hsc0x1 hsf hDeq hyy1 hzz
    · exact transportLeaf82 badI hep0 hh hyd ha hdl hff hsc1x1 hmcap hsf hwr hsc1x0 hcr0x0 hDeq hyy1 hzd0 hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf83 badI hep0 hh hm hyd ha hdl hg1 hff hsc0x1 hsf hcr1x0 hDeq hyy1 hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf84 badI hep0 hh hm hyd ha hdl hg1 hff hpe0x0 hsc1x1 hsf hcr1x0 hDeq hyy1 hzz
      · exact transportLeaf85 badI hep0 hh hyd ha hdl hg1 hff hpeq hloss hsc1x1 hmcap hsf hpe1x0 hcr1x0 hDeq hyy1 hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf86 badI hep0 hh hm hyd ha hdl hg1 hff hcr2x0 hcr2x1 hsc0x1 hsf hDeq hyy1 hzz
    · exact transportLeaf87 badI hep0 hh hyd hzd ha hdl hg1 hff hcr2x0 hcr2x1 hsc1x1 hmcap hsf hwr hDeq hyy1 hzz

private theorem logTight6413_three_away_plus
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
    (hres : 18 ≤ a + zz + 4 * sc) (hg1 : g1 = 0) (hzz : zz = 0) :
    2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz ≤ -6 := by
  by_contra! bad
  have badI : -6 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf88 badI hm hzd hpeq hg1 hdeq hloss hsc0x1 hmcap hsf hSeq hwr hcr0x0 hDeq hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf89 badI hep0 hzd hpe0x0 hpeq hg1 hdeq hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hzz
      · exact transportLeaf90 badI hzd ha hpeq hg1 hdeq hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf91 badI hg1_0 hyd hh hff ha hpeq hdeq hloss hsc0x1 hsf hSeq hcr1x0 hDeq hyy1 hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf92 badI hep0 hwp hh hff ha hpe0x1 hpeq hg1 hdeq hloss hsc1x1 hmcap hsf hSeq hDeq hyy1 hzz
      · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
        · exact transportLeaf93 badI hwp hh hcf hff ha hpeq hmp hg1 hdeq hloss hmcap hsf hpb0x1 hSeq hpe1x0 hwr hDeq hyy1 hzz
        · exact transportLeaf94 badI hep0 hwp hpb1x1 hh hcf hff ha hpeq hmp hg1 hdeq hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hzz
        · exact transportLeaf95 badI hep0 hwp hpb2x1 hh hcf hff ha hpeq hmp hg1 hdeq hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf96 badI hm hzd hpeq hcr2x1 hg1 hdeq hloss hsc0x1 hmcap hsf hSeq hwr hDeq hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf97 badI hep0 hzd hpe0x0 hpeq hcr2x1 hg1 hdeq hloss hsc1x1 hmcap hsf hSeq hwr hDeq hzz
      · exact transportLeaf98 badI hwp hzd hh hff hcr2x1 hg1 hdeq hsc1x1 hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hzz

private theorem logTight6413_three_away_minus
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
    (hres : 18 ≤ a + zz + 4 * sc) (hg1 : g1 = 0) (hzz : zz = 0) :
    2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc + 2 * zz ≤ -6 := by
  by_contra! bad
  have badI : -6 + 1 ≤ 2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc + 2 * zz := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
  · exact transportLeaf99 badI hep0 hm hzd hdl hpeq hg1 hdeq hloss hmcap hsf hSeq hwr hcr0x0 hDeq hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf100 badI hep0 hg1_0 hm hyd hdl hh hff ha hpeq hdeq hloss hsf hSeq hcr1x0 hDeq hyy1 hzz
    · exact transportLeaf101 badI hep0 hwp hdl hh hff ha hpeq hg1 hdeq hloss hmcap hsf hSeq hsc1x0 hDeq hyy1 hzz
  · exact transportLeaf102 badI hep0 hm hzd hdl hpeq hcr2x1 hg1 hdeq hloss hmcap hsf hSeq hwr hDeq hzz

private theorem logTight6413_three_near_first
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
    (hres : 18 ≤ a + zz + 4 * sc) (hg1 : 32 ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz ≤ -6 := by
  by_contra! bad
  have badI : -6 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf103 badI hm hzd hres hg1 hVeq ha hpeq hdeq hloss hsc0x1 hmcap hsf hSeq hwr hcr0x0 hDeq hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf104 badI hep0 hzd hres hg1 hVeq ha hpe0x0 hpeq hdeq hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hzz
      · exact transportLeaf105 badI hzd hres hVeq ha hpeq hdeq hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf106 badI hwp hzd hres hh hg1 hVeq hff ha hpeq hdeq hloss hsc0x1 hsf hSeq hDeq hyy1 hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf107 badI hep0 ho hwp hyd hzd hdl hg1 hVeq ha hpe0x1 hpeq hcr1x1 hdeq hloss hsc1x1 hsf hSeq hwr hDeq hzz
      · exact transportLeaf108 badI hep0 hyd hzd hdl hh hg1 hVeq hff ha hpeq hdeq hloss hmcap hsf hSeq hpe1x0 hcr1x0 hDeq hyy1 hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf109 badI hm hzd hres hg1 hVeq ha hpeq hcr2x1 hdeq hloss hsc0x1 hmcap hsf hSeq hwr hDeq hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf110 badI hep0 hm hyd hzd hdl hh hg1 hVeq hff ha hpe0x1 hpeq hcr2x0 hcr2x1 hdeq hloss hsf hSeq hDeq hyy1 hzz
      · exact transportLeaf111 badI hzd hres hVeq ha hpeq hcr2x1 hdeq hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hDeq hzz

private theorem logTight6413_three_near_second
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
    (hres : 18 ≤ a + zz + 4 * sc) (hg1 : 32 ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz ≤ -6 := by
  by_contra! bad
  have badI : -6 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf112 badI hm hyd hzd hres hh hff ha hpeq hloss hsc0x1 hmcap hsf hSeq hwr hcr0x0 hDeq hyy1 hzz
    · exact transportLeaf113 badI ho hyd hzd hres hh hff hpeq hloss hsc1x1 hmcap hsf hSeq hwr hsc1x0 hcr0x0 hDeq hyy1 hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf114 badI hwp hyd hres hh hff ha hpeq hloss hsc0x1 hsf hSeq hDeq hyy1 hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf115 badI hep0 ho hwp hyd hdl hg1 hpe0x0 hcr1x1 hsc1x1 hsf hwr hDeq hzd0 hzz
      · exact transportLeaf116 badI hep0 hyd hres hdl hh hg1 hff ha hpeq hloss hmcap hsf hSeq hpe1x0 hcr1x0 hDeq hyy1 hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf117 badI hP hyd hres hh hcf hff ha hpeq hloss hsc0x1 hsf hSeq hDeq hyy1 hzz
    · exact transportLeaf118 badI ho hyd hzd hres hh hff hpeq hcr2x1 hloss hsc1x1 hmcap hsf hSeq hwr hsc1x0 hDeq hyy1 hzz

private theorem logTight6413_one_away_plus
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
    (hres : -10 ≤ a + zz + 4 * sc) (hg1 : g1 = 0) (hzz : zz = 0) :
    2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz ≤ 6 := by
  by_contra! bad
  have badI : 6 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf119 hm hzd badI hpeq hg1 hdeq hloss hsc0x1 hmcap hsf hSeq hwr hcr0x0 hDeq hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf120 hep0 hzd badI hpe0x0 hpeq hg1 hdeq hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hzz
      · exact transportLeaf121 hh hg hzd badI hff hg1 hdeq hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hyy1 hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf122 hh hP ha badI hcf hff hpeq hg1 hdeq hloss hsc0x1 hsf hSeq hDeq hyy1 hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf123 hh hep0 hP ha badI hcf hff hpe0x1 hpe0x0 hg1 hdeq hsc1x1 hsf hSeq hDeq hyy1
      · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
        · exact transportLeaf124 hh hP ha badI hcf hff hpeq hmp hg1 hdeq hloss hmcap hsf hpb0x1 hSeq hpe1x0 hwr hDeq hyy1 hzz
        · exact transportLeaf125 hh hep0 hP ha hpb1x1 badI hcf hff hpeq hmp hg1 hdeq hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hzz
        · exact transportLeaf126 hh hep0 hP ha hpb2x1 badI hcf hff hpeq hmp hg1 hdeq hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf122 hh hP ha badI hcf hff hpeq hg1 hdeq hloss hsc0x1 hsf hSeq hDeq hyy1 hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf123 hh hep0 hP ha badI hcf hff hpe0x1 hpe0x0 hg1 hdeq hsc1x1 hsf hSeq hDeq hyy1
      · exact transportLeaf127 hh hP hg hzd badI hcf hff hpeq hcr2x1 hg1 hdeq hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hzz

private theorem logTight6413_one_away_minus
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
    (hres : -10 ≤ a + zz + 4 * sc) (hg1 : g1 = 0) (hzz : zz = 0) :
    2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc + 2 * zz ≤ 6 := by
  by_contra! bad
  have badI : 6 + 1 ≤ 2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc + 2 * zz := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  exact transportLeaf128 ho hep0 hP hm hdl badI hcf hpeq hg1 hdeq hloss hsf hSeq hDeq hzz

private theorem logTight6413_one_near_first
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
    (hres : -10 ≤ a + zz + 4 * sc) (hg1 : 32 ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz ≤ 6 := by
  by_contra! bad
  have badI : 6 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf129 ho hep0 hP ha hm hzd hdl hg1 badI hcf hVeq hpeq hdeq hloss hsc0x1 hsf hSeq hDeq hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf130 ho hep0 ha hg hzd hdl hg1 badI hVeq hpe0x0 hpeq hdeq hloss hsc1x1 hsf hSeq hcr0x0 hDeq hzz
      · exact transportLeaf131 hres ha hzd badI hVeq hpeq hdeq hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf129 ho hep0 hP ha hm hzd hdl hg1 badI hcf hVeq hpeq hdeq hloss hsc0x1 hsf hSeq hDeq hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf132 ho hep0 hP ha hzd hdl hg1 badI hcf hVeq hpe0x0 hpeq hdeq hloss hsc1x1 hsf hSeq hDeq hzz
      · exact transportLeaf133 ho hep0 hyd hzd hdl hg1 badI hVeq hpeq hdeq hloss hmcap hsf hSeq hpe1x0 hcr1x0 hDeq hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf134 ho hres ha hg hzd hg1 badI hVeq hpeq hcr2x1 hdeq hloss hsc0x1 hsf hSeq hDeq hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf135 ho hep0 ha hg hzd hdl hg1 badI hVeq hpe0x0 hpeq hcr2x1 hdeq hloss hsc1x1 hsf hSeq hDeq hzz
      · exact transportLeaf136 ho hep0 hyd hzd hdl hg1 badI hVeq hpeq hcr2x0 hcr2x1 hdeq hloss hmcap hsf hSeq hpe1x0 hDeq hzz

private theorem logTight6413_one_near_second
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
    (hres : -10 ≤ a + zz + 4 * sc) (hg1 : 32 ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz ≤ 6 := by
  by_contra! bad
  have badI : 6 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf137 hh hep0 ha hm hyd hzd hdl hsc0x0 badI hff hsc0x1 hsf hwr hcr0x0 hDeq hyy1 hzz
    · exact transportLeaf138 hh hres ha hyd hzd badI hff hpeq hloss hsc1x1 hmcap hsf hSeq hwr hsc1x0 hcr0x0 hDeq hyy1 hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf139 hh hep0 ha hm hyd hdl hg1 badI hff hsc0x1 hsf hcr1x0 hDeq hyy1 hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf140 hh hep0 ha hyd hdl hg1 badI hff hpe0x0 hsc1x1 hmcap hsf hcr1x0 hDeq hyy1 hzz
      · exact transportLeaf141 hh hep0 ha hyd hdl hg1 badI hff hpeq hloss hsc1x1 hmcap hsf hpe1x0 hcr1x0 hDeq hyy1 hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf142 hh hres ha hyd hg1 badI hff hpeq hcr2x0 hcr2x1 hloss hsc0x1 hsf hSeq hDeq hyy1 hzz
    · exact transportLeaf143 hh ho hres hyd hzd hg1 badI hff hpeq hcr2x0 hcr2x1 hloss hsc1x1 hmcap hsf hSeq hwr hDeq hyy1 hzz

private theorem logTight6413_zero_away_plus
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
    (hres : -11 ≤ a + zz + 4 * sc) (hg1 : g1 = 0) (hzz : zz = 0) :
    2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz ≤ 8 := by
  by_contra! bad
  have badI : 8 + 1 ≤ 2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc + 2 * zz := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf144 hm hzd badI hpeq hg1 hdeq hloss hsc0x1 hmcap hsf hSeq hwr hcr0x0 hDeq hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf145 hep0 hzd badI hpe0x0 hpeq hg1 hdeq hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hzz
      · exact transportLeaf146 hh hg hzd badI hff hg1 hdeq hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hyy1 hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf147 ho hP badI hcf hpeq hg1 hdeq hloss hsc0x1 hsf hSeq hDeq hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf148 hh ho hep0 hP badI hcf hff hpe0x1 hpe0x0 hg1 hdeq hsc1x1 hsf hSeq hDeq hyy1
      · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
        · exact transportLeaf149 hh hP ha badI hcf hff hpeq hmp hg1 hdeq hloss hmcap hsf hpb0x1 hSeq hpe1x0 hwr hDeq hyy1 hzz
        · exact transportLeaf150 hh hep0 hP ha hpb1x1 badI hcf hff hpeq hmp hg1 hdeq hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hzz
        · exact transportLeaf151 hh hep0 hP ha hpb2x1 badI hcf hff hpeq hmp hg1 hdeq hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf152 hh hP ha badI hcf hff hpeq hg1 hdeq hloss hsc0x1 hsf hSeq hDeq hyy1 hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf153 hep0 hzd badI hpe0x0 hpeq hcr2x1 hg1 hdeq hloss hsc1x1 hmcap hsf hSeq hwr hDeq hzz
      · exact transportLeaf154 hh ha hg hzd badI hff hpeq hcr2x1 hg1 hdeq hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hzz

private theorem logTight6413_zero_away_minus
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
    (hres : -11 ≤ a + zz + 4 * sc) (hg1 : g1 = 0) (hzz : zz = 0) :
    2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc + 2 * zz ≤ 8 := by
  by_contra! bad
  have badI : 8 + 1 ≤ 2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc + 2 * zz := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  exact transportLeaf155 ho hep0 hP hm hdl badI hcf hpeq hg1 hdeq hloss hsf hSeq hDeq hzz

private theorem logTight6413_zero_near_first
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
    (hres : -11 ≤ a + zz + 4 * sc) (hg1 : 32 ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz ≤ 8 := by
  by_contra! bad
  have badI : 8 + 1 ≤ -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv + 2 * zz := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf156 ho hep0 hP ha hm hzd hdl hg1 badI hcf hVeq hpeq hdeq hloss hsc0x1 hsf hSeq hDeq hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf157 hres hep0 ha hzd hg1 badI hVeq hpe0x0 hpeq hdeq hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hzz
      · exact transportLeaf158 hres ha hzd badI hVeq hpeq hdeq hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf156 ho hep0 hP ha hm hzd hdl hg1 badI hcf hVeq hpeq hdeq hloss hsc0x1 hsf hSeq hDeq hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf159 ho hep0 hm hyd hzd hdl hg1 badI hVeq hpe0x1 hpeq hdeq hloss hsf hSeq hcr1x0 hDeq hzz
      · exact transportLeaf160 ho hep0 hyd hzd hdl hg1 badI hVeq hpeq hdeq hloss hmcap hsf hSeq hpe1x0 hcr1x0 hDeq hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf161 ho hres hP ha hzd hg1 badI hcf hVeq hpeq hdeq hloss hsc0x1 hsf hSeq hDeq hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf162 ho hep0 hP ha hzd hdl hg1 badI hcf hVeq hpe0x0 hpeq hdeq hloss hsc1x1 hsf hSeq hDeq hzz
      · exact transportLeaf163 ho hep0 hyd hzd hdl hg1 badI hVeq hpeq hcr2x0 hcr2x1 hdeq hloss hmcap hsf hSeq hpe1x0 hDeq hzz

private theorem logTight6413_zero_near_second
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
    (hres : -11 ≤ a + zz + 4 * sc) (hg1 : 32 ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz ≤ 8 := by
  by_contra! bad
  have badI : 8 + 1 ≤ -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp + 2 * zz := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf164 hh hep0 hP ha hm hyd hdl badI hcf hff hsc0x1 hsf hDeq hyy1 hzz
    · exact transportLeaf165 hh hep0 hP ha hyd hzd hdl badI hcf hff hsc1x1 hmcap hsf hwr hcr0x0 hDeq hyy1 hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf164 hh hep0 hP ha hm hyd hdl badI hcf hff hsc0x1 hsf hDeq hyy1 hzz
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf166 hh hep0 hP ha hyd hdl badI hcf hff hpe0x0 hsc1x1 hmcap hsf hDeq hyy1 hzz
      · exact transportLeaf167 hh hep0 hP ha hyd hdl badI hcf hff hpeq hcr1x1 hloss hsf hpe1x0 hwr hDeq hyy1 hzd0 hzz
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact transportLeaf164 hh hep0 hP ha hm hyd hdl badI hcf hff hsc0x1 hsf hDeq hyy1 hzz
    · exact transportLeaf168 hh hep0 hP ha hyd hzd hdl badI hcf hff hcr2x1 hsc1x1 hmcap hsf hwr hDeq hyy1 hzz

theorem TerminalPointRows.log_tight_near {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (root32 : n.secondNumerator % 32 = 0)
    (rootPos : 0 < n.secondNumerator) :
    2 * n.secondNumerator + k.logTightBonus - 8 * n.terminalDenominator + n.signedCost - n.finalSource ≤
      2 * min n.logFirst n.logSecond := by
  have hsc := hsc_of data
  have hpe := hpe_of data
  have hpb := hpb_of (k := k) (n := n)
  have hg32 : 32 ≤ n.secondNumerator := by omega
  have hzd0 : n.secondDenominator = 0 := by rcases data.coprime_second with h | h <;> omega
  rw [mul_min_of_nonneg _ _ (by decide : (0 : ℤ) ≤ 2)]
  cases k with
  | exterior =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logTightBonus, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have h1 := logTight6413_exterior_near_first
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
       hg32 hzd0 (data.exteriorY1 rfl rootPos)
    have h2 := logTight6413_exterior_near_second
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
       hg32 hzd0 (data.exteriorY1 rfl rootPos)
    apply le_min
    · unfold TerminalPointNumbers.logFirst TerminalPointNumbers.signedCost; linarith only [h1]
    · unfold TerminalPointNumbers.logSecond TerminalPointNumbers.signedCost; linarith only [h2]
  | high =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logTightBonus, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have h1 := logTight6413_high_near_first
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
      (by have := data.high_resultant rfl (Or.inl rfl); omega) hg32 hzd0 (by have hz := data.originY1 rfl; rw [if_pos rootPos] at hz; exact hz)
    have h2 := logTight6413_high_near_second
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
      (by have := data.high_resultant rfl (Or.inl rfl); omega) hg32 hzd0 (by have hz := data.originY1 rfl; rw [if_pos rootPos] at hz; exact hz)
    apply le_min
    · unfold TerminalPointNumbers.logFirst TerminalPointNumbers.signedCost; linarith only [h1]
    · unfold TerminalPointNumbers.logSecond TerminalPointNumbers.signedCost; linarith only [h2]
  | exception =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logTightBonus, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have h1 := logTight6413_exception_near_first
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
      (by have := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega) hg32 hzd0 (by have hz := data.originY1 rfl; rw [if_pos rootPos] at hz; exact hz)
    have h2 := logTight6413_exception_near_second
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
      (by have := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega) hg32 hzd0 (by have hz := data.originY1 rfl; rw [if_pos rootPos] at hz; exact hz)
    apply le_min
    · unfold TerminalPointNumbers.logFirst TerminalPointNumbers.signedCost; linarith only [h1]
    · unfold TerminalPointNumbers.logSecond TerminalPointNumbers.signedCost; linarith only [h2]
  | three =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logTightBonus, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have h1 := logTight6413_three_near_first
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
      (by have := data.three_resultant rfl; omega) hg32 hzd0 (by have hz := data.originY1 rfl; rw [if_pos rootPos] at hz; exact hz)
    have h2 := logTight6413_three_near_second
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
      (by have := data.three_resultant rfl; omega) hg32 hzd0 (by have hz := data.originY1 rfl; rw [if_pos rootPos] at hz; exact hz)
    apply le_min
    · unfold TerminalPointNumbers.logFirst TerminalPointNumbers.signedCost; linarith only [h1]
    · unfold TerminalPointNumbers.logSecond TerminalPointNumbers.signedCost; linarith only [h2]
  | one =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logTightBonus, mul_one] at hsc hpe hpb ⊢
    have h1 := logTight6413_one_near_first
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
      (by have := data.one_resultant rfl; omega) hg32 hzd0 (by have hz := data.originY1 rfl; rw [if_pos rootPos] at hz; exact hz)
    have h2 := logTight6413_one_near_second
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
      (by have := data.one_resultant rfl; omega) hg32 hzd0 (by have hz := data.originY1 rfl; rw [if_pos rootPos] at hz; exact hz)
    apply le_min
    · unfold TerminalPointNumbers.logFirst TerminalPointNumbers.signedCost; linarith only [h1]
    · unfold TerminalPointNumbers.logSecond TerminalPointNumbers.signedCost; linarith only [h2]
  | zero =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logTightBonus, mul_one] at hsc hpe hpb ⊢
    have h1 := logTight6413_zero_near_first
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
      (by have := data.zero_resultant rfl; omega) hg32 hzd0 (by have hz := data.originY1 rfl; rw [if_pos rootPos] at hz; exact hz)
    have h2 := logTight6413_zero_near_second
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
      (by have := data.zero_resultant rfl; omega) hg32 hzd0 (by have hz := data.originY1 rfl; rw [if_pos rootPos] at hz; exact hz)
    apply le_min
    · unfold TerminalPointNumbers.logFirst TerminalPointNumbers.signedCost; linarith only [h1]
    · unfold TerminalPointNumbers.logSecond TerminalPointNumbers.signedCost; linarith only [h2]

theorem TerminalPointRows.log_tight_away {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (rootZero : n.secondNumerator = 0) :
    2 * n.secondNumerator + k.logTightBonus - 8 * n.terminalDenominator + n.signedCost - n.finalSource +
      2 * |n.logSigma| ≤ 0 := by
  have hsc := hsc_of data
  have hpe := hpe_of data
  have hpb := hpb_of (k := k) (n := n)
  cases k with
  | exterior =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logTightBonus, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have h1 := logTight6413_exterior_away_plus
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
       rootZero data.second_source_simple
    have h2 := logTight6413_exterior_away_minus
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
       rootZero data.second_source_simple
    unfold TerminalPointNumbers.logSigma TerminalPointNumbers.signedCost
    rcases le_total 0 (3 * n.determinantRoot - 2 * n.terminalDenominator - n.resultantDirection - n.finalSource) with hs | hs
    · rw [abs_of_nonneg hs]; linarith only [h1]
    · rw [abs_of_nonpos hs]; linarith only [h2]
  | high =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logTightBonus, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have h1 := logTight6413_high_away_plus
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
      (by have := data.high_resultant rfl (Or.inl rfl); omega) rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    have h2 := logTight6413_high_away_minus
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
      (by have := data.high_resultant rfl (Or.inl rfl); omega) rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    unfold TerminalPointNumbers.logSigma TerminalPointNumbers.signedCost
    rcases le_total 0 (3 * n.determinantRoot - 2 * n.terminalDenominator - n.resultantDirection - n.finalSource) with hs | hs
    · rw [abs_of_nonneg hs]; linarith only [h1]
    · rw [abs_of_nonpos hs]; linarith only [h2]
  | exception =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logTightBonus, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have h1 := logTight6413_exception_away_plus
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
      (by have := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega) rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    have h2 := logTight6413_exception_away_minus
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
      (by have := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega) rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    unfold TerminalPointNumbers.logSigma TerminalPointNumbers.signedCost
    rcases le_total 0 (3 * n.determinantRoot - 2 * n.terminalDenominator - n.resultantDirection - n.finalSource) with hs | hs
    · rw [abs_of_nonneg hs]; linarith only [h1]
    · rw [abs_of_nonpos hs]; linarith only [h2]
  | three =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logTightBonus, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have h1 := logTight6413_three_away_plus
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
      (by have := data.three_resultant rfl; omega) rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    have h2 := logTight6413_three_away_minus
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
      (by have := data.three_resultant rfl; omega) rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    unfold TerminalPointNumbers.logSigma TerminalPointNumbers.signedCost
    rcases le_total 0 (3 * n.determinantRoot - 2 * n.terminalDenominator - n.resultantDirection - n.finalSource) with hs | hs
    · rw [abs_of_nonneg hs]; linarith only [h1]
    · rw [abs_of_nonpos hs]; linarith only [h2]
  | one =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logTightBonus, mul_one] at hsc hpe hpb ⊢
    have h1 := logTight6413_one_away_plus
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
      (by have := data.one_resultant rfl; omega) rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    have h2 := logTight6413_one_away_minus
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
      (by have := data.one_resultant rfl; omega) rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    unfold TerminalPointNumbers.logSigma TerminalPointNumbers.signedCost
    rcases le_total 0 (3 * n.determinantRoot - 2 * n.terminalDenominator - n.resultantDirection - n.finalSource) with hs | hs
    · rw [abs_of_nonneg hs]; linarith only [h1]
    · rw [abs_of_nonpos hs]; linarith only [h2]
  | zero =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logTightBonus, mul_one] at hsc hpe hpb ⊢
    have h1 := logTight6413_zero_away_plus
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
      (by have := data.zero_resultant rfl; omega) rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    have h2 := logTight6413_zero_away_minus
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
      (by have := data.zero_resultant rfl; omega) rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    unfold TerminalPointNumbers.logSigma TerminalPointNumbers.signedCost
    rcases le_total 0 (3 * n.determinantRoot - 2 * n.terminalDenominator - n.resultantDirection - n.finalSource) with hs | hs
    · rw [abs_of_nonneg hs]; linarith only [h1]
    · rw [abs_of_nonpos hs]; linarith only [h2]

/-- Scaled pointwise logarithmic estimate for doubled target (`8*I` scale). -/
theorem terminal_log_site_tight {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
    (x : F) {U v : FractionRing F[X]} (vn : v ≠ 0)
    (dv : rationalDerivative v ≠ 0) (j : ℕ) (eq : U = v ^ (2 ^ j))
    (g target denOrder sigma : ℤ)
    (gn : 0 ≤ g) (denDiv : 8 * ((2 ^ j : ℕ) : ℤ) ∣ denOrder)
    (order : 4 * ord x U = denOrder + sigma)
    (near : 0 < g → 0 < target → target ≤ 8 * ord x (U + 1))
    (away : g = 0 → target + 2 * |sigma| ≤ 0) :
    target - (if 0 < g then 8 * ((2 ^ j : ℕ) : ℤ) else 0) ≤
      8 * ((2 ^ j : ℕ) : ℤ) * ord x (rationalDerivative v / v) := by
  let I : ℤ := (2 ^ j : ℕ)
  let m := ord x (rationalDerivative v / v)
  have ip : 0 < I := by dsimp only [I]; positivity
  have vl : -(ord x v % 2) ≤ m := terminal_log_lower x vn dv
  have min : -1 ≤ m := by omega
  have mn := mul_le_mul_of_nonneg_left min (show 0 ≤ 8 * I by omega)
  have n : v + 1 ≠ 0 := by
    intro z
    apply dv
    have t := (eq_neg_of_add_eq_zero_left z).trans (CharTwo.neg_eq _)
    rw [t, ← map_one (algebraMap F[X] (FractionRing F[X])), rationalDerivative_algebraMap, derivative_one, map_zero]
  have uz : U + 1 = (v + 1) ^ (2 ^ j) := by rw [eq, add_pow_char_pow _ _ 2 j, one_pow]
  have od : ord x U = I * ord x v := by rw [eq, ord_pow x vn] <;> rfl
  have ou : ord x (U + 1) = I * ord x (v + 1) := by rw [uz, ord_pow x n] <;> rfl
  by_cases gp : 0 < g
  · rw [ite_eq_left gp]
    change target - 8 * I ≤ 8 * I * m
    by_cases tp : 0 < target
    · have a := near gp tp
      rw [ou] at a
      have vpos : 0 < ord x (v + 1) := by
        by_contra! lo
        have cp := mul_nonpos_of_nonneg_of_nonpos ip.le lo
        linarith only [cp, a, tp]
      have b := terminal_log_near x vn dv n vpos
      have b' := mul_le_mul_of_nonneg_left b (show 0 ≤ 8 * I by omega)
      change 8 * I * (ord x (v + 1) - 1) ≤ 8 * I * m at b'
      nlinarith only [a, b']
    · nlinarith only [tp, mn]
  · have gz : g = 0 := by omega
    rw [ite_eq_right gp, sub_zero]
    have a := away gz
    change target ≤ 8 * I * m
    by_cases mz : 0 ≤ m
    · have abs := abs_nonneg sigma
      have b := mul_nonneg (show 0 ≤ 8 * I by omega) mz
      linarith only [a, abs, b]
    have me : m = -1 := by omega
    have odd : ord x v % 2 = 1 := by omega
    obtain ⟨z, dz⟩ := denDiv
    change denOrder = 8 * I * z at dz
    have s : sigma = (4 * I) * (ord x v - 2 * z) := by
      rw [od, dz] at order
      nlinarith only [order]
    have non : ord x v - 2 * z ≠ 0 := by omega
    have w : 1 ≤ |ord x v - 2 * z| := by
      rcases le_total 0 (ord x v - 2 * z) with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_nonpos h]; omega
    have h := mul_le_mul_of_nonneg_left w (show 0 ≤ 4 * I by omega)
    rw [s, abs_mul, abs_of_nonneg (show 0 ≤ 4 * I by omega)] at a
    rw [me]
    nlinarith only [a, h]

/-- Global summed tight logarithmic budget for `2*G - 8*D + C - 3*Y`. -/
theorem terminal_power_of_log_budget_tight {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2] [IsAlgClosed F]
    (U : FractionRing F[X]) (j : ℕ) (hi : 5 ≤ j) (G_p D_p C_p Y_p : FractionRing F[X])
    (bonus denOrder sigma : F → ℤ)
    (gn : ∀ x, 0 ≤ ord x G_p)
    (gdiv : ∀ x, ((2 ^ j : ℕ) : ℤ) ∣ ord x G_p)
    (ddiv : ∀ x, ((2 ^ j : ℕ) : ℤ) ∣ denOrder x)
    (order : ∀ x, 4 * ord x U = denOrder x + sigma x)
    (near : ∀ x, let target := 2 * ord x G_p + bonus x - 8 * ord x D_p + ord x C_p - ord x Y_p;
      0 < ord x G_p → 0 < target → target ≤ 8 * ord x (U + 1))
    (away : ∀ x, ord x G_p = 0 → bonus x - 8 * ord x D_p + ord x C_p - ord x Y_p + 2 * |sigma x| ≤ 0)
    (markers : Finset F) (bonus_zero : ∀ x ∉ markers, bonus x = 0)
    (lower : ℤ)
    (total : lower ≤ ∑ x ∈ markers, bonus x)
    (positive : 0 < 7 * spatialDegree G_p - 32 * spatialDegree D_p + 4 * spatialDegree C_p - 4 * spatialDegree Y_p + 4 * lower) :
    ∃ V : FractionRing F[X], U = V ^ (2 ^ (j - 4)) := by
  rcases terminal_power_or_derivative U (j - 4) with h | ⟨i, ih, v, dv, eq⟩
  · exact h
  have vn : v ≠ 0 := fun z => dv (by
    rw [z, ← map_zero (algebraMap F[X] (FractionRing F[X])), rationalDerivative_algebraMap, derivative_zero, map_zero])
  let I : ℤ := (2 ^ i : ℕ)
  let H : ℤ := (2 ^ j : ℕ)
  let log := rationalDerivative v / v
  let sites := (terminalSupport G_p ∪ terminalSupport D_p) ∪
    ((terminalSupport C_p ∪ terminalSupport Y_p) ∪ (terminalSupport log ∪ markers))
  have gs : terminalSupport G_p ⊆ sites := Finset.subset_union_left.trans Finset.subset_union_left
  have ds : terminalSupport D_p ⊆ sites := Finset.subset_union_right.trans Finset.subset_union_left
  have cs : terminalSupport C_p ⊆ sites :=
    Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_right)
  have ys : terminalSupport Y_p ⊆ sites :=
    Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_right)
  have ls : terminalSupport log ⊆ sites :=
    Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right)
  have ms : markers ⊆ sites :=
    Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right)
  have ip : 0 < I := by dsimp only [I]; positivity
  have jd : i + 5 ≤ j := by omega
  have h32 : 32 * I ≤ H := by
    calc
      32 * I = ((2 ^ (i + 5) : ℕ) : ℤ) := by unfold I; rw [pow_add, Nat.cast_mul]; ring
      _ ≤ H := by unfold H; exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) jd)
  have hdvd : 8 * I ∣ H := by
    have eq₁ : 8 * I = ((2 ^ (i + 3) : ℕ) : ℤ) := by unfold I; rw [pow_add, Nat.cast_mul]; ring
    rw [eq₁]
    unfold H
    exact_mod_cast pow_dvd_pow 2 (show i + 3 ≤ j by omega)
  have haway (x : F) (zero : ord x G_p = 0) :
      2 * ord x G_p + bonus x - 8 * ord x D_p + ord x C_p - ord x Y_p + 2 * |sigma x| ≤ 0 := by
    rw [zero, mul_zero, zero_add]
    exact away x zero
  have localProof (x : F) (_ : x ∈ sites) :
      2 * ord x G_p + bonus x - 8 * ord x D_p + ord x C_p - ord x Y_p -
        (if 0 < ord x G_p then 8 * I else 0) ≤ 8 * I * ord x log :=
    terminal_log_site_tight x vn dv i eq _ _ _ _ (gn x) (hdvd.trans (ddiv x))
      (order x) (near x) (haway x)
  have allowance (x : F) (_ : x ∈ sites) : 4 * (if 0 < ord x G_p then 8 * I else 0) ≤ ord x G_p := by
    by_cases gp : 0 < ord x G_p
    · rw [ite_eq_left gp]
      have dv : H ∣ ord x G_p := gdiv x
      have h := Int.le_of_dvd gp dv
      linarith only [h, h32]
    · rw [ite_eq_right gp, mul_zero]
      exact gn x
  have lsum := Finset.sum_le_sum localProof
  have asum := Finset.sum_le_sum allowance
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    terminal_sum_degree _ _ gs, terminal_sum_degree _ _ ds, terminal_sum_degree _ _ cs,
    terminal_sum_degree _ _ ys, terminal_sum_degree _ _ ls] at lsum asum
  have b : (∑ x ∈ sites, bonus x) = ∑ x ∈ markers, bonus x :=
    (Finset.sum_subset ms (fun x _ h => bonus_zero x h)).symm
  rw [b] at lsum
  have dl : spatialDegree log ≤ -1 := terminal_log_degree vn dv
  have neg := mul_le_mul_of_nonneg_left dl (show 0 ≤ 8 * I by omega)
  nlinarith only [lsum, asum, total, positive, neg, ip]

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

noncomputable def terminalTransportLogTightBonus (D : KerD45Data) (x : L) : ℤ :=
  6 * alphaThreeCredit D x - 6 * terminalSiteCredit (fun i => D.k i = 1) x -
    8 * terminalSiteCredit (fun i => D.k i = 0) x

noncomputable def terminalTransportLogTightSites (D : KerD45Data) : Finset L :=
  alphaThreeSites D ∪ (terminalMarkedSites (fun i => D.k i = 1) ∪ terminalMarkedSites (fun i => D.k i = 0))

theorem terminalTransportLogTightBonus_zero (D : KerD45Data) (x : L)
    (out : x ∉ terminalTransportLogTightSites D) : terminalTransportLogTightBonus D x = 0 := by
  have ht : x ∉ alphaThreeSites D := fun h => out (Finset.mem_union_left _ h)
  have ho : x ∉ terminalMarkedSites (fun i => D.k i = 1) :=
    fun h => out (Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have hz : x ∉ terminalMarkedSites (fun i => D.k i = 0) :=
    fun h => out (Finset.mem_union_right _ (Finset.mem_union_right _ h))
  simp only [terminalTransportLogTightBonus, alphaThreeCredit, terminalSiteCredit, ht, ho, hz,
    ite_false, mul_zero, sub_zero]

private theorem one_card_tight (D : KerD45Data) :
    (@Finset.filter I (fun i : I => D.k i = 1) (fun _ => Classical.propDecidable _) Finset.univ).card = D.n1 := by
  unfold KerD45Data.n1
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

private theorem zero_card_tight (D : KerD45Data) :
    (@Finset.filter I (fun i : I => D.k i = 0) (fun _ => Classical.propDecidable _) Finset.univ).card = D.n0 := by
  unfold KerD45Data.n0
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

theorem terminalTransportLogTightBonus_sum (D : KerD45Data) (cap : ∀ i, D.k i ≤ 3) :
    6 * (D.n3 : ℤ) - 6 * (D.n1 : ℤ) - 8 * (D.n0 : ℤ) ≤
      ∑ x ∈ terminalTransportLogTightSites D, terminalTransportLogTightBonus D x := by
  let s := terminalTransportLogTightSites D
  have ht : alphaThreeSites D ⊆ s := Finset.subset_union_left
  have ho : terminalMarkedSites (fun i => D.k i = 1) ⊆ s :=
    Finset.subset_union_left.trans Finset.subset_union_right
  have hz : terminalMarkedSites (fun i => D.k i = 0) ⊆ s :=
    Finset.subset_union_right.trans Finset.subset_union_right
  change _ ≤ ∑ x ∈ s, terminalTransportLogTightBonus D x
  unfold terminalTransportLogTightBonus
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_three_credit D cap s ht, sum_terminalSiteCredit _ _ ho, sum_terminalSiteCredit _ _ hz,
    one_card_tight, zero_card_tight]

theorem site_logTightBonus {D : KerD45Data} {z : L} {k : TerminalSiteKind}
    (atSite : TerminalSiteAt D z k) :
    k.logTightBonus = terminalTransportLogTightBonus D z := by
  have t := atSite.site_values.2.2
  unfold terminalTransportLogTightBonus
  rw [t]
  cases atSite with
  | exterior n =>
    simp only [terminalSiteCredit_exterior _ _ n]; decide
  | high j jj eq _ =>
    simp only [terminalSiteCredit_at _ _ _ jj, eq, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; decide
  | exception j jj ex =>
    simp only [terminalSiteCredit_at _ _ _ jj, ex.1, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; decide
  | three j jj eq =>
    simp only [terminalSiteCredit_at _ _ _ jj, eq, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, ite_false]; decide
  | one j jj eq =>
    simp only [terminalSiteCredit_at _ _ _ jj, eq, show (1 : ℕ) ≠ 0 by decide, ite_true, ite_false]; decide
  | zero j jj eq =>
    simp only [terminalSiteCredit_at _ _ _ jj, eq, show (0 : ℕ) ≠ 1 by decide, ite_true, ite_false]; decide

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5600

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

private theorem nz_t (f : K[X]) (h : f ≠ 0) : planeMap f ≠ 0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

noncomputable def terminalLogTightTarget (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (r : K[X]) (bonus : L → ℤ) (x : L) : ℤ :=
  2 * ord x (ext (planeMap (A.secondG B))) + bonus x - 8 * ord x (ext (A.terminalD B)) +
    ord x (ext (terminalCost s p q r)) - ord x (ext (A.terminalY B))

structure TerminalLogTightPlaceRows (data : A.TerminalData B r) (bonus : L → ℤ) : Prop where
  near : ∀ x : L, 0 < ord x (ext (planeMap (A.secondG B))) →
    0 < terminalLogTightTarget A B r bonus x →
    terminalLogTightTarget A B r bonus x ≤
      2 * min (ord x (ext (terminalLogErrA data))) (ord x (ext (terminalLogErrB A B)))
  away : ∀ x : L, ord x (ext (planeMap (A.secondG B))) = 0 →
    terminalLogTightTarget A B r bonus x + 2 * |terminalLogSigma data x| ≤ 0

theorem native_terminal_log_tight_place_rows
    (data : A.TerminalData B r) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (j : ℕ) (level : 5 ≤ j) (J : K[X]) (Jn : J ≠ 0) (gPow : A.secondG B = J ^ (2 ^ j)) :
    TerminalLogTightPlaceRows data (terminalTransportLogTightBonus D) := by
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  have cost (x : L) := terminalCost_order s p q r un data.det_ne x
  constructor
  · intro x pos _
    obtain ⟨kind, site⟩ := exists_terminalSiteAt D cap x
    obtain ⟨m, pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x site
    have root32 : (data.pointNumbers x m).secondNumerator % 32 = 0 := by
      have d := terminal_power_multiple j 5 level J Jn x
      change ord x (ext (planeMap (A.secondG B))) % 32 = 0
      rwa [← gPow] at d
    obtain ⟨e1, e2⟩ := terminalLogError_orders data x
    have e1' : ord x (ext (terminalLogErrA data)) = (data.pointNumbers x m).logFirst := by
      rw [e1]
      unfold TerminalPointNumbers.logFirst NativeAlphaData.TerminalData.pointNumbers
      change _ = ord x (ext (planeMap B.den)) + ord x (ext (planeMap (D.gj 2))) +
        ord x (ext data.S) + 2 * (ord x (ext (planeMap (A.secondG B))) -
        3 * ord x (ext (A.terminalD B))) - 2 * ord x (ext (A.terminalV B)) - ord x (ext (A.terminalY B))
      ring
    unfold terminalLogTightTarget
    rw [cost x, ← site_logTightBonus site, e1', e2]
    exact pr.log_tight_near root32 pos
  · intro x zero
    obtain ⟨kind, site⟩ := exists_terminalSiteAt D cap x
    obtain ⟨m, pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x site
    unfold terminalLogTightTarget
    rw [cost x, ← site_logTightBonus site]
    exact pr.log_tight_away zero

theorem native_terminal_log_lift_tight (data : A.TerminalData B r)
    (p0 : s.P0 ≠ 0) (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (j : ℕ) (level : 5 ≤ j) (J e : K[X]) (Jn : J ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j))
    (C₄ : EL) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
    (bonus : L → ℤ) (localRows : TerminalLogTightPlaceRows data bonus)
    (markers : Finset L) (bonus_zero : ∀ x ∉ markers, bonus x = 0)
    (b : ℤ) (total : b ≤ ∑ x ∈ markers, bonus x)
    (positive : 0 < 7 * spatialDegree (planeMap (A.secondG B)) - 32 * spatialDegree (A.terminalD B) +
      4 * spatialDegree (terminalCost s p q r) - 4 * spatialDegree (A.terminalY B) + 4 * b) :
    ∃ root : EL, terminalNormalizedV A B j e C₄ = root ^ (2 ^ (j - 4)) := by
  let u := terminalNormalizedV A B j e C₄
  by_cases atOne : u + 1 = 0
  · refine ⟨1, ?_⟩
    rw [one_pow]
    exact (eq_neg_of_add_eq_zero_left atOne).trans (CharTwo.neg_eq _)
  let g := ext (planeMap (A.secondG B))
  let d := ext (A.terminalD B)
  let k := ext A.terminalK
  let cost := ext (terminalCost s p q r)
  let v := ext (A.terminalV B)
  let f := ext data.S
  let y := ext (A.terminalY B)
  let zd := ext (planeMap B.den)
  let z := (ext (planeMap e)) ^ (2 ^ (j - 2))
  have nz₀ (w : E) (h : w ≠ 0) : ext w ≠ 0 := (_root_.map_ne_zero ext).mpr h
  have Dn : d ≠ 0 := nz₀ _ data.den_ne
  have Vn : v ≠ 0 := nz₀ _ data.terminalV_ne
  have Sn : f ≠ 0 := nz₀ _ data.S_ne
  have Yn : y ≠ 0 := nz₀ _ (A.terminalY_ne B)
  have En : e ≠ 0 := fun z => B.den_ne (by rw [dPow, z, zero_pow (by positivity)])
  have zn : z ≠ 0 := pow_ne_zero _ (nz₀ _ (nz_t _ En))
  have cn : C₄ ≠ 0 := fun z => mul_ne_zero (mul_ne_zero Vn Sn) Yn
    (by rw [← cPow, z, zero_pow (by decide)])
  have pw : (2 : ℕ) ^ (j - 2) * 4 = 2 ^ j := by
    rw [← show (2 : ℕ) ^ 2 = 4 by decide, ← pow_add, Nat.sub_add_cancel ((by decide : 2 ≤ 5).trans level)]
  have zEq : z ^ 4 = zd := by
    unfold z zd
    rw [← pow_mul, pw, dPow, map_pow, map_pow]
  have id : (u + 1) ^ 4 = ext (terminalLogErrA data) + ext (terminalLogErrB A B) := by
    have clearance : d = ext B.next * ext (A.terminalCross B) := by
      unfold d NativeAlphaData.terminalD
      rw [map_mul]
    have core := congrArg ext data.fourth_error_identity
    simp only [map_mul, map_add, map_pow] at core
    have val := terminal_normalized_fourth d v f y zd z
      (ext ((planeMap (C A.gamma)) ^ 2 * planeMap (D.gj 2))) (ext (A.terminalZ B))
      g (ext (planeMap A.layer.den)) (ext B.next) (ext (A.terminalCross B)) C₄
      Vn Sn Yn (nz₀ _ B.next_ne) (nz₀ _ data.terminalCross_ne) zEq cPow clearance
      (by simpa only [v, f, y, zd, d, g, NativeAlphaData.TerminalData.fourthErrA,
          NativeAlphaData.TerminalData.fourthErrB, map_mul, map_pow, map_div₀] using core)
    simpa only [u, terminalNormalizedV, z, d, v, f, y, zd, g, terminalLogErrA, terminalLogErrB,
      map_mul, map_pow, map_div₀] using val
  have gLo (x : L) : 0 ≤ ord x g := by
    change 0 ≤ ord x (ext (planeMap (A.secondG B)))
    rw [extended_polynomial_order]; positivity
  have gd (x : L) : ((2 ^ j : ℕ) : ℤ) ∣ ord x g := by
    change ((2 ^ j : ℕ) : ℤ) ∣ ord x (ext (planeMap (A.secondG B)))
    rw [gPow, map_pow, map_pow, ord_pow x (nz₀ _ (nz_t _ Jn))]
    exact dvd_mul_right _ _
  have zdDiv (x : L) : ((2 ^ j : ℕ) : ℤ) ∣ ord x zd := by
    change ((2 ^ j : ℕ) : ℤ) ∣ ord x (ext (planeMap B.den))
    rw [dPow, map_pow, map_pow, ord_pow x (nz₀ _ (nz_t _ En))]
    exact dvd_mul_right _ _
  have uOrder (x : L) : 4 * ord x u = ord x zd + terminalLogSigma data x := by
    have eq := terminal_normalized_order x d v f y zd z C₄ Dn Vn Sn Yn zn cn zEq cPow
    have Vord : ord x v = ord x k - 2 * ord x d := by
      unfold v NativeAlphaData.terminalV
      rw [map_div₀, map_pow, ord_div x (nz₀ _ data.root_ne) (pow_ne_zero 2 Dn), ord_pow x Dn] <;> rfl
    change 4 * ord x u = ord x zd + (3 * ord x k - 2 * ord x d - ord x f - ord x y)
    change 4 * ord x u = _ at eq
    linarith only [eq, Vord]
  have aN : terminalLogErrA data ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz_t _ B.den_ne)
      (mul_ne_zero (pow_ne_zero _ (nz_t _ (C_ne_zero.mpr A.gamma_ne))) (nz_t _ D.g2_ne_zero)))
      (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
      (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.terminalY_ne B))
  have bN : terminalLogErrB A B ≠ 0 :=
    div_ne_zero (mul_ne_zero (nz_t _ data.secondG_ne) (nz_t _ A.layer.den_ne)) data.terminalCross_ne
  have n : ext (terminalLogErrA data) + ext (terminalLogErrB A B) ≠ 0 :=
    fun zero => pow_ne_zero 4 atOne (id.trans zero)
  have near (x : L) (h : 0 < ord x g)
      (t : 0 < 2 * ord x g + bonus x - 8 * ord x d + ord x cost - ord x y) :
      2 * ord x g + bonus x - 8 * ord x d + ord x cost - ord x y ≤ 8 * ord x (u + 1) := by
    have m := min_le_ord_add x (nz₀ _ aN) (nz₀ _ bN) n
    rw [← id, ord_pow x atOne] at m
    push_cast at m
    have b := localRows.near x h t
    unfold terminalLogTightTarget at b
    change 2 * ord x g + bonus x - 8 * ord x d + ord x cost - ord x y ≤
      2 * min (ord x (ext (terminalLogErrA data))) (ord x (ext (terminalLogErrB A B))) at b
    linarith only [b, m]
  have away (x : L) (h : ord x g = 0) :
      bonus x - 8 * ord x d + ord x cost - ord x y + 2 * |terminalLogSigma data x| ≤ 0 := by
    have e := localRows.away x h
    unfold terminalLogTightTarget at e
    change 2 * ord x g + bonus x - 8 * ord x d + ord x cost - ord x y + 2 * |terminalLogSigma data x| ≤ 0 at e
    rwa [h, mul_zero, zero_add] at e
  have uN_0 := native_shifted_quotient_nonzero s p0 q r q2 r2
  have cN : terminalCost s p q r ≠ 0 := inv_ne_zero (mul_ne_zero uN_0 data.det_ne)
  have pos : 0 < 7 * spatialDegree g - 32 * spatialDegree d + 4 * spatialDegree cost - 4 * spatialDegree y + 4 * b := by
    unfold g d cost y
    rw [spatialDegree_extend _ _ (nz_t _ data.secondG_ne), spatialDegree_extend _ _ data.den_ne,
      spatialDegree_extend _ _ cN, spatialDegree_extend _ _ (A.terminalY_ne B)]
    exact positive
  exact terminal_power_of_log_budget_tight u j level g d cost y bonus (fun x => ord x zd)
    (terminalLogSigma data) gLo gd zdDiv uOrder near away markers bonus_zero b total pos

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
