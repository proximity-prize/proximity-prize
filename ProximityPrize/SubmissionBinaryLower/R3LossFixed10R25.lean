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
def TerminalSiteKind.lossIBonusFixed10R25 : TerminalSiteKind → ℤ
  | .three => -121
  | .one => 46
  | .zero => 46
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

private theorem transportLeaf0 {o g g1 zd wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ g1) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ zd) (u6 : 2 * ep ≤ k) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : fw = wp + (R - g1)) (u9 : g1 = chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf1 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ g1) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : ep ≤ th - m) (u8 : fw = wp + (R - g1)) (u9 : g1 = chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : o = 2 * e2 + zz) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf2 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 0 ≤ zd) (u4 : 2 * ep ≤ k) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g1 = 0) (u9 : g1 = chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  omega

private theorem transportLeaf3 {o g1 wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g1) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ wp) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : fw = wp + (R - g1)) (u8 : g1 = chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : o = 2 * e2 + zz) (u12 : x = e2 + wp) (u13 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf4 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g1) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  omega

private theorem transportLeaf5 {o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ wp) (u4 : 2 * ep ≤ k) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : g - R - pb ≤ P) (u9 : g1 = 0) (u10 : g1 = chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf6 {h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ th - ep - h) (u4 : 0 ≤ wp) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 0) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf7 {h o g g1 yd P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ g1) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 0 ≤ yd) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : P = e2 + 2 * wp) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : wp = g1 + yd) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]

private theorem transportLeaf8 {o g1 P wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ g1) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g1 = chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : x = e2 + wp) (u14 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf9 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ g1) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf10 {a h o g g1 zd wp m yy zz e2 th k loss R x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : g + zd ≤ wp) (u9 : g1 = 0) (u10 : g1 = chg) (u11 : loss ≤ 2 * m - th) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  omega

private theorem transportLeaf11 {g1 chg H : ℤ} (u0 : 0 ≤ chg) (u1 : 16 ≤ H) (u2 : g1 = 0) (u3 : g1 = chg + H) : False := by
  linarith only [u0, u1, u2, u3]

private theorem transportLeaf12 {o g g1 zd wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ g1) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ zd) (u6 : 2 * ep ≤ k) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : fw = wp + (R - g1)) (u9 : g1 = chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  omega

private theorem transportLeaf13 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g1) (u2 : 0 ≤ zd) (u3 : 2 * ep ≤ k) (u4 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : ep ≤ th - m) (u6 : fw = wp + (R - g1)) (u7 : g1 = chg) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th) (u10 : o = 2 * e2 + zz) (u11 : th = o + 2 * g) (u12 : th ≤ 2 * m) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  omega

private theorem transportLeaf14 {a h o g g1 zd wp m yy zz e2 th k kr loss R x Vv sc ep chg az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 0 ≤ zd) (u4 : 2 * ep ≤ k) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : Vv = kr - 2 * x) (u8 : a + h = 2 * o + yy) (u9 : az = 64 * rho) (u10 : g1 = 0) (u11 : g1 = chg) (u12 : k = 2 * kr) (u13 : loss ≤ 2 * m - th) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : th ≤ 2 * m) (u20 : wp = g + zd) (u21 : x = e2 + wp) (u22 : yy ≤ 1) (u23 : zz = 1) : False := by
  omega

private theorem transportLeaf15 {o g1 yd wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * ep ≤ k) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : fw = wp + (R - g1)) (u7 : g1 = 0) (u8 : g1 = chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : o = 2 * e2 + zz) (u12 : wp = g1 + yd) (u13 : x = e2 + wp) (u14 : zz = 1) : False := by
  omega

private theorem transportLeaf16 {a h o g g1 zd wp m yy zz e2 th k kr loss R x Vv sc ep chg az dn : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ wp) (u4 : 2 * ep ≤ k) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : Vv = kr - 2 * x) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : g1 = 0) (u12 : g1 = chg) (u13 : k = 2 * kr) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th = o + 2 * g) (u18 : th ≤ 2 * m) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zd = 1024 * dn) (u22 : zz = 1) : False := by
  rcases (show wp ≤ (0:ℤ) ∨ (1:ℤ) ≤ wp by omega) with split0|split0
  · rcases (show e2 ≤ (-1:ℤ) ∨ (0:ℤ) ≤ e2 by omega) with split1|split1
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1]
    · rcases (show R ≤ (-1:ℤ) ∨ (0:ℤ) ≤ R by omega) with split2|split2
      · rcases (show dn ≤ (1:ℤ) ∨ (2:ℤ) ≤ dn by omega) with split3|split3
        · rcases (show sc ≤ (2:ℤ) ∨ (3:ℤ) ≤ sc by omega) with split4|split4
          · rcases (show Vv ≤ (1:ℤ) ∨ (2:ℤ) ≤ Vv by omega) with split5|split5
            · rcases (show az ≤ (256:ℤ) ∨ (257:ℤ) ≤ az by omega) with split6|split6
              · rcases (show e2 ≤ (0:ℤ) ∨ (1:ℤ) ≤ e2 by omega) with split7|split7
                · rcases (show g ≤ (-1:ℤ) ∨ (0:ℤ) ≤ g by omega) with split8|split8
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                  · rcases (show dn ≤ (0:ℤ) ∨ (1:ℤ) ≤ dn by omega) with split9|split9
                    · rcases (show Vv ≤ (0:ℤ) ∨ (1:ℤ) ≤ Vv by omega) with split10|split10
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                      · rcases (show az ≤ (0:ℤ) ∨ (1:ℤ) ≤ az by omega) with split11|split11
                        · rcases (show dn ≤ (-1:ℤ) ∨ (0:ℤ) ≤ dn by omega) with split12|split12
                          · rcases (show az ≤ (-256:ℤ) ∨ (-255:ℤ) ≤ az by omega) with split13|split13
                            · rcases (show dn ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ dn by omega) with split14|split14
                              · rcases (show az ≤ (-512:ℤ) ∨ (-511:ℤ) ≤ az by omega) with split15|split15
                                · rcases (show dn ≤ (-3:ℤ) ∨ (-2:ℤ) ≤ dn by omega) with split16|split16
                                  · rcases (show az ≤ (-768:ℤ) ∨ (-767:ℤ) ≤ az by omega) with split17|split17
                                    · rcases (show dn ≤ (-4:ℤ) ∨ (-3:ℤ) ≤ dn by omega) with split18|split18
                                      · rcases (show az ≤ (-1024:ℤ) ∨ (-1023:ℤ) ≤ az by omega) with split19|split19
                                        · rcases (show dn ≤ (-5:ℤ) ∨ (-4:ℤ) ≤ dn by omega) with split20|split20
                                          · rcases (show az ≤ (-1280:ℤ) ∨ (-1279:ℤ) ≤ az by omega) with split21|split21
                                            · rcases (show dn ≤ (-6:ℤ) ∨ (-5:ℤ) ≤ dn by omega) with split22|split22
                                              · rcases (show az ≤ (-1536:ℤ) ∨ (-1535:ℤ) ≤ az by omega) with split23|split23
                                                · rcases (show dn ≤ (-7:ℤ) ∨ (-6:ℤ) ≤ dn by omega) with split24|split24
                                                  · rcases (show az ≤ (-1792:ℤ) ∨ (-1791:ℤ) ≤ az by omega) with split25|split25
                                                    · rcases (show dn ≤ (-8:ℤ) ∨ (-7:ℤ) ≤ dn by omega) with split26|split26
                                                      · rcases (show az ≤ (-2048:ℤ) ∨ (-2047:ℤ) ≤ az by omega) with split27|split27
                                                        · rcases (show dn ≤ (-9:ℤ) ∨ (-8:ℤ) ≤ dn by omega) with split28|split28
                                                          · rcases (show az ≤ (-2304:ℤ) ∨ (-2303:ℤ) ≤ az by omega) with split29|split29
                                                            · rcases (show dn ≤ (-10:ℤ) ∨ (-9:ℤ) ≤ dn by omega) with split30|split30
                                                              · rcases (show az ≤ (-2560:ℤ) ∨ (-2559:ℤ) ≤ az by omega) with split31|split31
                                                                · rcases (show dn ≤ (-11:ℤ) ∨ (-10:ℤ) ≤ dn by omega) with split32|split32
                                                                  · rcases (show az ≤ (-2816:ℤ) ∨ (-2815:ℤ) ≤ az by omega) with split33|split33
                                                                    · rcases (show dn ≤ (-12:ℤ) ∨ (-11:ℤ) ≤ dn by omega) with split34|split34
                                                                      · rcases (show az ≤ (-3072:ℤ) ∨ (-3071:ℤ) ≤ az by omega) with split35|split35
                                                                        · grind
                                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32, split33, split34, split35]
                                                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32, split33, split34]
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32, split33]
                                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31]
                                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29]
                                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27]
                                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25]
                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23]
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21]
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17]
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4]
        · rcases (show sc ≤ (2:ℤ) ∨ (3:ℤ) ≤ sc by omega) with split4|split4
          · rcases (show dn ≤ (2:ℤ) ∨ (3:ℤ) ≤ dn by omega) with split5|split5
            · rcases (show g ≤ (-1:ℤ) ∨ (0:ℤ) ≤ g by omega) with split6|split6
              · rcases (show e2 ≤ (0:ℤ) ∨ (1:ℤ) ≤ e2 by omega) with split7|split7
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7]
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7]
              · rcases (show az ≤ (512:ℤ) ∨ (513:ℤ) ≤ az by omega) with split7|split7
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7]
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7]
            · rcases (show e2 ≤ (0:ℤ) ∨ (1:ℤ) ≤ e2 by omega) with split6|split6
              · rcases (show g ≤ (-1:ℤ) ∨ (0:ℤ) ≤ g by omega) with split7|split7
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7]
                · rcases (show Vv ≤ (0:ℤ) ∨ (1:ℤ) ≤ Vv by omega) with split8|split8
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                  · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split9|split9
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                    · rcases (show g ≤ (0:ℤ) ∨ (1:ℤ) ≤ g by omega) with split10|split10
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                      · rcases (show m ≤ (1:ℤ) ∨ (2:ℤ) ≤ m by omega) with split11|split11
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                        · rcases (show g ≤ (1:ℤ) ∨ (2:ℤ) ≤ g by omega) with split12|split12
                          · rcases (show loss ≤ (-1:ℤ) ∨ (0:ℤ) ≤ loss by omega) with split13|split13
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                            · rcases (show az ≤ (1792:ℤ) ∨ (1793:ℤ) ≤ az by omega) with split14|split14
                              · rcases (show dn ≤ (6:ℤ) ∨ (7:ℤ) ≤ dn by omega) with split15|split15
                                · rcases (show az ≤ (1536:ℤ) ∨ (1537:ℤ) ≤ az by omega) with split16|split16
                                  · rcases (show dn ≤ (5:ℤ) ∨ (6:ℤ) ≤ dn by omega) with split17|split17
                                    · rcases (show az ≤ (1280:ℤ) ∨ (1281:ℤ) ≤ az by omega) with split18|split18
                                      · rcases (show dn ≤ (4:ℤ) ∨ (5:ℤ) ≤ dn by omega) with split19|split19
                                        · rcases (show az ≤ (1024:ℤ) ∨ (1025:ℤ) ≤ az by omega) with split20|split20
                                          · rcases (show dn ≤ (3:ℤ) ∨ (4:ℤ) ≤ dn by omega) with split21|split21
                                            · rcases (show az ≤ (768:ℤ) ∨ (769:ℤ) ≤ az by omega) with split22|split22
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21]
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17]
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                              · rcases (show dn ≤ (7:ℤ) ∨ (8:ℤ) ≤ dn by omega) with split15|split15
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                                · rcases (show Vv ≤ (1:ℤ) ∨ (2:ℤ) ≤ Vv by omega) with split16|split16
                                  · rcases (show dn ≤ (8:ℤ) ∨ (9:ℤ) ≤ dn by omega) with split17|split17
                                    · rcases (show az ≤ (2048:ℤ) ∨ (2049:ℤ) ≤ az by omega) with split18|split18
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                    · rcases (show az ≤ (2304:ℤ) ∨ (2305:ℤ) ≤ az by omega) with split18|split18
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                      · rcases (show dn ≤ (9:ℤ) ∨ (10:ℤ) ≤ dn by omega) with split19|split19
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                        · rcases (show az ≤ (2560:ℤ) ∨ (2561:ℤ) ≤ az by omega) with split20|split20
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                          · rcases (show dn ≤ (10:ℤ) ∨ (11:ℤ) ≤ dn by omega) with split21|split21
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21]
                                            · rcases (show az ≤ (2816:ℤ) ∨ (2817:ℤ) ≤ az by omega) with split22|split22
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                              · rcases (show dn ≤ (11:ℤ) ∨ (12:ℤ) ≤ dn by omega) with split23|split23
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23]
                                                · rcases (show az ≤ (3072:ℤ) ∨ (3073:ℤ) ≤ az by omega) with split24|split24
                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                  · rcases (show dn ≤ (12:ℤ) ∨ (13:ℤ) ≤ dn by omega) with split25|split25
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25]
                                                    · rcases (show az ≤ (3328:ℤ) ∨ (3329:ℤ) ≤ az by omega) with split26|split26
                                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                      · rcases (show dn ≤ (13:ℤ) ∨ (14:ℤ) ≤ dn by omega) with split27|split27
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27]
                                                        · rcases (show az ≤ (3584:ℤ) ∨ (3585:ℤ) ≤ az by omega) with split28|split28
                                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                          · rcases (show dn ≤ (14:ℤ) ∨ (15:ℤ) ≤ dn by omega) with split29|split29
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29]
                                                            · rcases (show az ≤ (3840:ℤ) ∨ (3841:ℤ) ≤ az by omega) with split30|split30
                                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                              · rcases (show dn ≤ (15:ℤ) ∨ (16:ℤ) ≤ dn by omega) with split31|split31
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31]
                                                                · rcases (show az ≤ (4096:ℤ) ∨ (4097:ℤ) ≤ az by omega) with split32|split32
                                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                  · rcases (show dn ≤ (16:ℤ) ∨ (17:ℤ) ≤ dn by omega) with split33|split33
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32, split33]
                                                                    · rcases (show az ≤ (4352:ℤ) ∨ (4353:ℤ) ≤ az by omega) with split34|split34
                                                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32, split33, split34]
                                                                      · rcases (show dn ≤ (17:ℤ) ∨ (18:ℤ) ≤ dn by omega) with split35|split35
                                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32, split33, split34, split35]
                                                                        · grind
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4, split5, split6]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2, split3, split4]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0]

private theorem transportLeaf17 {a o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 2 * ep ≤ k) (u3 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u4 : P = e2 + 2 * wp) (u5 : fw = wp + (R - g1)) (u6 : g - R - pb ≤ P) (u7 : g1 = 0) (u8 : g1 = chg) (u9 : loss = -(o + 2 * fw)) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : pb = 0) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : th ≤ 2 * m) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  omega

private theorem transportLeaf18 {a h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 0 ≤ h) (u3 : 2 * ep ≤ k) (u4 : 2 * pb - (th - ep - h) = 0) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : g - R - pb ≤ P) (u9 : g1 = 0) (u10 : g1 = chg) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : th ≤ 2 * m) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  omega

private theorem transportLeaf19 {a h o g g1 P wp m yy zz e2 th k loss R x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yy) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 1) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : g - R - pb ≤ P) (u10 : g1 = 0) (u11 : g1 = chg) (u12 : loss ≤ 2 * m - th) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : th ≤ 2 * m) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  rcases (show g ≤ (-1:ℤ) ∨ (0:ℤ) ≤ g by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]
  · rcases (show wp ≤ (0:ℤ) ∨ (1:ℤ) ≤ wp by omega) with split1|split1
    · rcases (show e2 ≤ (-1:ℤ) ∨ (0:ℤ) ≤ e2 by omega) with split2|split2
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2]
      · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split3|split3
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1]

private theorem transportLeaf20 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g1) (u2 : 0 ≤ m) (u3 : 0 ≤ zd) (u4 : 2 * ep ≤ k) (u5 : 2 * m ≤ th) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : fw = wp + (R - g1)) (u8 : g + zd ≤ wp) (u9 : g1 = chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : th = o + 2 * g) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  omega

private theorem transportLeaf21 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 2 * ep ≤ k) (u4 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : ep ≤ th - m) (u6 : fw = wp + (R - g1)) (u7 : g + zd ≤ wp) (u8 : g1 = 0) (u9 : g1 = chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : o = 2 * e2 + zz) (u13 : th = o + 2 * g) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  rcases (show x ≤ (-1:ℤ) ∨ (0:ℤ) ≤ x by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0]
  · rcases (show R ≤ (-1:ℤ) ∨ (0:ℤ) ≤ R by omega) with split1|split1
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1]

private theorem transportLeaf22 {a h o g g1 zd wp m yy zz e2 th k kr loss R fw x Vv sc ep chg az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 0 ≤ zd) (u4 : 2 * ep ≤ k) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : Vv = kr - 2 * x) (u8 : a + h = 2 * o + yy) (u9 : az = 64 * rho) (u10 : fw = wp + (R - g1)) (u11 : g + zd ≤ wp) (u12 : g1 = 0) (u13 : g1 = chg) (u14 : k = 2 * kr) (u15 : loss = -(o + 2 * fw)) (u16 : m ≤ 2 * th) (u17 : o = 2 * e2 + zz) (u18 : sc = k + R - g1) (u19 : th - m - a = 2 * R) (u20 : th = o + 2 * g) (u21 : th ≤ 2 * m) (u22 : x = e2 + wp) (u23 : yy ≤ 1) (u24 : zz = 1) : False := by
  rcases (show rho ≤ (-1:ℤ) ∨ (0:ℤ) ≤ rho by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]
  · rcases (show g ≤ (0:ℤ) ∨ (1:ℤ) ≤ g by omega) with split1|split1
    · rcases (show fw ≤ (0:ℤ) ∨ (1:ℤ) ≤ fw by omega) with split2|split2
      · rcases (show rho ≤ (0:ℤ) ∨ (1:ℤ) ≤ rho by omega) with split3|split3
        · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split4|split4
          · rcases (show e2 ≤ (-1:ℤ) ∨ (0:ℤ) ≤ e2 by omega) with split5|split5
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1]

private theorem transportLeaf23 {g1 chg H blocks : ℤ} (u0 : H = 1024) (u1 : chg = 2048 * blocks) (u2 : g1 = H) (u3 : g1 = chg) : False := by
  omega

private theorem transportLeaf24 {o g g1 zd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : fw = wp + (R - g1)) (u8 : g1 - H ≤ chg) (u9 : g1 = H) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf25 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 2 * ep ≤ k) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : ep ≤ th - m) (u7 : fw = wp + (R - g1)) (u8 : g1 - H ≤ chg) (u9 : g1 = H) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : o = 2 * e2 + zz) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf26 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 2 * ep ≤ k) (u3 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u4 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u5 : H = 1024) (u6 : P = e2 + 2 * wp) (u7 : Vv = kr - 2 * x) (u8 : az = 64 * rho) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = H) (u12 : g1 = chg + H) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : o = 2 * e2 + zz) (u17 : pb = 0) (u18 : sc = k + R - g1) (u19 : th - m - a = 2 * R) (u20 : th = o + 2 * g) (u21 : wp = g + zd) (u22 : x = e2 + wp) (u23 : zd = 0) (u24 : zz = 0) : False := by
  rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]

private theorem transportLeaf27 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 0 ≤ h) (u3 : 2 * ep ≤ k) (u4 : 2 * pb - (th - ep - h) = 0) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : Vv = kr - 2 * x) (u10 : az = 64 * rho) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : g1 = H) (u15 : k = 2 * kr) (u16 : loss = -(o + 2 * fw)) (u17 : loss ≤ 2 * m - th) (u18 : o = 2 * e2 + zz) (u19 : sc = k + R - g1) (u20 : th - m - a = 2 * R) (u21 : th = o + 2 * g) (u22 : wp = g + zd) (u23 : x = e2 + wp) (u24 : zd = 0) (u25 : zz = 0) : False := by
  rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0]

private theorem transportLeaf28 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 0 ≤ h) (u3 : 0 ≤ th - ep - h) (u4 : 0 ≤ zd) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u9 : H = 1024) (u10 : P = e2 + 2 * wp) (u11 : Vv = kr - 2 * x) (u12 : az = 64 * rho) (u13 : fw = wp + (R - g1)) (u14 : g - R - pb ≤ P) (u15 : g1 - H ≤ chg) (u16 : g1 = H) (u17 : k = 2 * kr) (u18 : loss = -(o + 2 * fw)) (u19 : loss ≤ 2 * m - th) (u20 : o = 2 * e2 + zz) (u21 : sc = k + R - g1) (u22 : th - m - a = 2 * R) (u23 : th = o + 2 * g) (u24 : wp = g + zd) (u25 : x = e2 + wp) (u26 : zz = 0) : False := by
  rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0]
  · rcases (show pb ≤ (0:ℤ) ∨ (1:ℤ) ≤ pb by omega) with split1|split1
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1]

private theorem transportLeaf29 {o g1 yd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * ep ≤ k) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : H = 1024) (u7 : fw = wp + (R - g1)) (u8 : g1 - H ≤ chg) (u9 : g1 = H) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf30 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf31 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * ep ≤ k) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : H = 1024) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 - H ≤ chg) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf32 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf33 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 1) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf34 {o g1 P wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 2 * ep ≤ k) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : g1 - H ≤ chg) (u9 : g1 = H) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : x = e2 + wp) (u14 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf35 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 2 * ep ≤ k) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : ep ≤ th - m) (u7 : fw = wp + (R - g1)) (u8 : g + zd ≤ wp) (u9 : g1 - H ≤ chg) (u10 : g1 = H) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : th = o + 2 * g) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf36 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 - H ≤ chg) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf37 {o g g1 zd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : fw = wp + (R - g1)) (u10 : g1 = chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf38 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g1 = chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf39 {o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 2 * H ≤ g1) (u3 : 2 * ep ≤ k) (u4 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : H = 1024) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : g - R - pb ≤ P) (u9 : g1 = chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf40 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ zd) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf41 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ zd) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 1) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf42 {o g1 yd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : fw = wp + (R - g1)) (u9 : g1 = chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf43 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf44 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf45 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf46 {h o g g1 yd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : H = 1024) (u10 : P = e2 + 2 * wp) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = chg) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : wp = g1 + yd) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf47 {o g g1 zd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 0) (u14 : o = 2 * e2 + zz) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf48 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf49 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf50 {o g g1 zd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf51 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 2 * H ≤ g1) (u3 : 2 * ep ≤ k) (u4 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : H = 1024) (u6 : ep ≤ th - m) (u7 : fw = wp + (R - g1)) (u8 : g1 - H ≤ chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf52 {o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H blocks : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 2 * H ≤ g1) (u3 : 2 * ep ≤ k) (u4 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : H = 1024) (u6 : P = e2 + 2 * wp) (u7 : chg = 2048 * blocks) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 = chg + H) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : pb = 0) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  omega

private theorem transportLeaf53 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H blocks : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ zd) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : chg = 2048 * blocks) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = chg + H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : zz = 0) : False := by
  omega

private theorem transportLeaf54 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H blocks : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ th - ep - h) (u3 : 0 ≤ zd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : P = e2 + 2 * wp) (u10 : chg = 2048 * blocks) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = chg + H) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : o = 2 * e2 + zz) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : zz = 0) : False := by
  omega

private theorem transportLeaf55 {o g1 P wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf56 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf57 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf58 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf59 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf60 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 - H ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf61 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf62 {a o g g1 zd wp zz e2 k loss R fw x sc chg : ℤ} (u0 : 0 ≤ a + zz + 4 * sc) (u1 : 0 ≤ g) (u2 : 0 ≤ g1) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : a = 0) (u7 : fw = wp + (R - g1)) (u8 : g1 = chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf63 {a o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g1) (u2 : 0 ≤ zd) (u3 : 2 * ep ≤ k) (u4 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : a = 0) (u6 : fw = wp + (R - g1)) (u7 : g1 = chg) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : th - m - a = 2 * R) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf64 {a o g1 yd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g1) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * ep ≤ k) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : a = 0) (u7 : ep ≤ a + 2 * R) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g1 = chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf65 {a o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ wp) (u3 : 2 * ep ≤ k) (u4 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : P = e2 + 2 * wp) (u6 : a = 0) (u7 : fw = wp + (R - g1)) (u8 : g - R - pb ≤ P) (u9 : g1 = 0) (u10 : g1 = chg) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf66 {a h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ wp) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : a = 0) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 0) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf67 {a h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ th - ep - h) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a = 0) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = 0) (u13 : g1 = chg) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  omega

private theorem transportLeaf68 {o g g1 zd wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ g1) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ zd) (u6 : 2 * ep ≤ k) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : fw = wp + (R - g1)) (u9 : g + zd ≤ wp) (u10 : g1 = chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf69 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g1) (u2 : 0 ≤ zd) (u3 : 2 * ep ≤ k) (u4 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : ep ≤ th - m) (u6 : fw = wp + (R - g1)) (u7 : g + zd ≤ wp) (u8 : g1 = chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th = o + 2 * g) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf70 {a o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g1) (u2 : 0 ≤ zd) (u3 : 2 * ep ≤ k) (u4 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : a = 0) (u6 : fw = wp + (R - g1)) (u7 : g + zd ≤ wp) (u8 : g1 = chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf71 {g1 chg H : ℤ} (u0 : 0 ≤ chg) (u1 : H = 1024) (u2 : g1 = 0) (u3 : g1 = chg + H) : False := by
  linarith only [u0, u1, u2, u3]

private theorem transportLeaf72 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 2 * ep ≤ k) (u4 : 2 * m ≤ th) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : fw = wp + (R - g1)) (u7 : g1 = H) (u8 : g1 = chg + H) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : o = 2 * e2 + zz) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  omega

private theorem transportLeaf73 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 2 * ep ≤ k) (u3 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u4 : ep ≤ th - m) (u5 : fw = wp + (R - g1)) (u6 : g1 - H ≤ chg) (u7 : g1 = H) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th) (u10 : o = 2 * e2 + zz) (u11 : th = o + 2 * g) (u12 : th ≤ 2 * m) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  omega

private theorem transportLeaf74 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 2 * ep ≤ k) (u3 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u4 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u5 : H = 1024) (u6 : Vv = kr - 2 * x) (u7 : a = 0) (u8 : az = 64 * rho) (u9 : fw = wp + (R - g1)) (u10 : g1 = H) (u11 : g1 = chg + H) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th - m - a = 2 * R) (u19 : th = o + 2 * g) (u20 : wp = g + zd) (u21 : x = e2 + wp) (u22 : zz = 1) : False := by
  rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0]
  · rcases (show R ≤ (-342:ℤ) ∨ (-341:ℤ) ≤ R by omega) with split1|split1
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1]

private theorem transportLeaf75 {o g1 yd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * ep ≤ k) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : H = 1024) (u7 : fw = wp + (R - g1)) (u8 : g1 - H ≤ chg) (u9 : g1 = H) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf76 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * ep ≤ k) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : H = 1024) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 - H ≤ chg) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf77 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * ep ≤ k) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : H = 1024) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 - H ≤ chg) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf78 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf79 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 1) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf80 {a o g g1 yd zd wp zz e2 k loss R fw x sc chg H : ℤ} (u0 : 0 ≤ a + zz + 4 * sc) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u4 : H = 1024) (u5 : a = 0) (u6 : fw = wp + (R - g1)) (u7 : g + zd = g1 + yd) (u8 : g + zd ≤ wp) (u9 : g1 - H ≤ chg) (u10 : g1 = H) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf81 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 2 * ep ≤ k) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : H = 1024) (u7 : ep ≤ th - m) (u8 : fw = wp + (R - g1)) (u9 : g + zd = g1 + yd) (u10 : g + zd ≤ wp) (u11 : g1 - H ≤ chg) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf82 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 - H ≤ chg) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf83 {a h o g1 P wp yy zz e2 k loss R fw x sc chg H : ℤ} (u0 : 0 ≤ P) (u1 : 0 ≤ a + zz + 4 * sc) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 2 * H ≤ g1) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : H = 1024) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g1 = chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf84 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 2 * H ≤ g1) (u3 : 2 * ep ≤ k) (u4 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : H = 1024) (u6 : ep ≤ th - m) (u7 : fw = wp + (R - g1)) (u8 : g1 = chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf85 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg H : ℤ} (u0 : 0 ≤ a + zz + 4 * sc) (u1 : 0 ≤ zd) (u2 : 2 * H ≤ g1) (u3 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u4 : H = 1024) (u5 : a = 0) (u6 : fw = wp + (R - g1)) (u7 : g1 = chg) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf86 {o g1 yd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : fw = wp + (R - g1)) (u9 : g1 = chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf87 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf88 {o g g1 yd P wp m zz e2 k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : P = e2 + 2 * wp) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : pb = 0) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf89 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf90 {h o g g1 yd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u9 : H = 1024) (u10 : P = e2 + 2 * wp) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = chg) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : wp = g1 + yd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf91 {a h o g g1 zd wp yy zz e2 k loss R fw x sc chg H : ℤ} (u0 : 0 ≤ a + zz + 4 * sc) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 2 * H ≤ g1) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 0) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf92 {a h o g1 wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ wp) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf93 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg H : ℤ} (u0 : 0 ≤ a + zz + 4 * sc) (u1 : 0 ≤ zd) (u2 : 2 * H ≤ g1) (u3 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u4 : H = 1024) (u5 : a = 0) (u6 : fw = wp + (R - g1)) (u7 : g + zd ≤ wp) (u8 : g1 = chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf94 {o g1 P wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf95 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 - H ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf96 {a o g g1 zd wp m zz e2 th k loss R fw x ep chg H blocks : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 2 * H ≤ g1) (u3 : 2 * ep ≤ k) (u4 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : H = 1024) (u6 : a = 0) (u7 : chg = 2048 * blocks) (u8 : fw = wp + (R - g1)) (u9 : g1 - H ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  omega

private theorem transportLeaf97 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf98 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf99 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf100 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf101 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 - H ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf102 {a o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : a = 0) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf103 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * ep ≤ k) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : a + h = 2 * o + yy) (u7 : ep ≤ a + 2 * R) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g1 = 0) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  omega

private theorem transportLeaf104 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ th - ep - h) (u3 : 0 ≤ yd) (u4 : 1 ≤ a) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = 0) (u13 : g1 = chg) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 0) : False := by
  omega

private theorem transportLeaf105 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 0 ≤ zd) (u4 : 2 * ep ≤ k) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g + zd ≤ wp) (u9 : g1 = 0) (u10 : g1 = chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  omega

private theorem transportLeaf106 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 2 * ep ≤ k) (u4 : 2 * m ≤ th) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : fw = wp + (R - g1)) (u7 : g1 - H ≤ chg) (u8 : g1 = H) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : o = 2 * e2 + zz) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  omega

private theorem transportLeaf107 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 1 ≤ a) (u2 : 2 * ep ≤ k) (u3 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u4 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u5 : H = 1024) (u6 : P = e2 + 2 * wp) (u7 : Vv = kr - 2 * x) (u8 : az = 64 * rho) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 - H ≤ chg) (u12 : g1 = H) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : o = 2 * e2 + zz) (u17 : pb = 0) (u18 : sc = k + R - g1) (u19 : th - m - a = 2 * R) (u20 : th = o + 2 * g) (u21 : wp = g + zd) (u22 : x = e2 + wp) (u23 : zd = 0) (u24 : zz = 1) : False := by
  rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]

private theorem transportLeaf108 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a + zz + 4 * sc) (u2 : 0 ≤ h) (u3 : 1 ≤ a) (u4 : 2 * pb - (th - ep - h) = 0) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : Vv = kr - 2 * x) (u10 : az = 64 * rho) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : g1 = H) (u15 : k = 2 * kr) (u16 : loss = -(o + 2 * fw)) (u17 : loss ≤ 2 * m - th) (u18 : o = 2 * e2 + zz) (u19 : sc = k + R - g1) (u20 : th - m - a = 2 * R) (u21 : th = o + 2 * g) (u22 : wp = g + zd) (u23 : x = e2 + wp) (u24 : zd = 0) (u25 : zz = 1) : False := by
  rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0]

private theorem transportLeaf109 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ th - ep - h) (u3 : 0 ≤ zd) (u4 : 1 ≤ a) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u9 : H = 1024) (u10 : P = e2 + 2 * wp) (u11 : Vv = kr - 2 * x) (u12 : az = 64 * rho) (u13 : fw = wp + (R - g1)) (u14 : g - R - pb ≤ P) (u15 : g1 - H ≤ chg) (u16 : g1 = H) (u17 : k = 2 * kr) (u18 : loss = -(o + 2 * fw)) (u19 : loss ≤ 2 * m - th) (u20 : o = 2 * e2 + zz) (u21 : sc = k + R - g1) (u22 : th - m - a = 2 * R) (u23 : th = o + 2 * g) (u24 : wp = g + zd) (u25 : x = e2 + wp) (u26 : zz = 1) : False := by
  rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0]
  · rcases (show pb ≤ (0:ℤ) ∨ (1:ℤ) ≤ pb by omega) with split1|split1
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1]

private theorem transportLeaf110 {o g g1 yd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 2 * ep ≤ k) (u4 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : H = 1024) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : g - R - pb ≤ P) (u9 : g1 - H ≤ chg) (u10 : g1 = H) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : pb = 0) (u16 : th = o + 2 * g) (u17 : wp = g1 + yd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf111 {h o g g1 yd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 - H ≤ chg) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf112 {h o g g1 yd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 1) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 - H ≤ chg) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf113 {a h o g g1 yd zd wp m yy zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ m) (u3 : 0 ≤ yd) (u4 : 1 ≤ a) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 - H ≤ chg) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 0) (u16 : o = 2 * e2 + zz) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf114 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 1 ≤ a) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 - H ≤ chg) (u14 : g1 = H) (u15 : loss = -(o + 2 * fw)) (u16 : loss ≤ 2 * m - th) (u17 : o = 2 * e2 + zz) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf115 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 1 ≤ a) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 - H ≤ chg) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf116 {o g g1 zd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : fw = wp + (R - g1)) (u10 : g1 = chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf117 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 0 ≤ zd) (u4 : 1 ≤ a) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : a + h = 2 * o + yy) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf118 {o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 2 * H ≤ g1) (u3 : 2 * ep ≤ k) (u4 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : H = 1024) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : g - R - pb ≤ P) (u9 : g1 = chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf119 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ zd) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf120 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ zd) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 1) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf121 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf122 {o g g1 zd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 0) (u14 : o = 2 * e2 + zz) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf123 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf124 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf125 {o g g1 zd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf126 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 2 * H ≤ g1) (u3 : 2 * ep ≤ k) (u4 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : H = 1024) (u6 : ep ≤ th - m) (u7 : fw = wp + (R - g1)) (u8 : g1 - H ≤ chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf127 {a o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H blocks : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 1 ≤ a) (u2 : 2 * H ≤ g1) (u3 : 2 * ep ≤ k) (u4 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : H = 1024) (u6 : P = e2 + 2 * wp) (u7 : chg = 2048 * blocks) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 = chg + H) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zd = 0) (u20 : zz = 1) : False := by
  omega

private theorem transportLeaf128 {a h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H blocks : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 1 ≤ a) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : chg = 2048 * blocks) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = chg + H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : zd = 0) (u21 : zz = 1) : False := by
  omega

private theorem transportLeaf129 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H blocks : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ th - ep - h) (u3 : 0 ≤ zd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : P = e2 + 2 * wp) (u10 : chg = 2048 * blocks) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = chg + H) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : o = 2 * e2 + zz) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : zz = 1) : False := by
  omega

private theorem transportLeaf130 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g + zd ≤ wp) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf131 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf132 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg az : ℤ} (u0 : 0 ≤ g1) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u5 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u6 : Vv = kr - 2 * x) (u7 : a = 1) (u8 : fw = wp + (R - g1)) (u9 : g1 = chg) (u10 : k = 2 * kr) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : m + 4 ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  rcases (show az ≤ (0:ℤ) ∨ (1:ℤ) ≤ az by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]

private theorem transportLeaf133 {a o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 18 ≤ a + zz + 4 * sc) (u3 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u4 : a = 1) (u5 : ep ≤ a + 2 * R) (u6 : fw = wp + (R - g1)) (u7 : g1 = 0) (u8 : g1 = chg) (u9 : loss = -(o + 2 * fw)) (u10 : m + 4 ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th = o + 2 * g) (u14 : th ≤ 2 * m) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf134 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ g1) (u1 : 0 ≤ zd) (u2 : 18 ≤ a + zz + 4 * sc) (u3 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u4 : a = 1) (u5 : fw = wp + (R - g1)) (u6 : g1 = chg) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th) (u9 : m + 4 ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th - m - a = 2 * R) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf135 {a h o g1 yd zd wp yy zz e2 k kr loss R fw x Vv sc chg az dn : ℤ} (u0 : 0 ≤ yd) (u1 : 18 ≤ a + zz + 4 * sc) (u2 : 2 ≤ h) (u3 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u4 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u5 : Vv = kr - 2 * x) (u6 : a + h = 2 * o + yy) (u7 : a = 1) (u8 : fw = wp + (R - g1)) (u9 : g1 = 0) (u10 : g1 = chg) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 0) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zd = 1024 * dn) (u20 : zz = 0) : False := by
  rcases (show e2 ≤ (0:ℤ) ∨ (1:ℤ) ≤ e2 by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0]
  · rcases (show R ≤ (-1:ℤ) ∨ (0:ℤ) ≤ R by omega) with split1|split1
    · rcases (show Vv ≤ (2:ℤ) ∨ (3:ℤ) ≤ Vv by omega) with split2|split2
      · rcases (show dn ≤ (1:ℤ) ∨ (2:ℤ) ≤ dn by omega) with split3|split3
        · rcases (show az ≤ (256:ℤ) ∨ (257:ℤ) ≤ az by omega) with split4|split4
          · rcases (show dn ≤ (0:ℤ) ∨ (1:ℤ) ≤ dn by omega) with split5|split5
            · rcases (show Vv ≤ (0:ℤ) ∨ (1:ℤ) ≤ Vv by omega) with split6|split6
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6]
              · rcases (show az ≤ (0:ℤ) ∨ (1:ℤ) ≤ az by omega) with split7|split7
                · rcases (show dn ≤ (-1:ℤ) ∨ (0:ℤ) ≤ dn by omega) with split8|split8
                  · rcases (show az ≤ (-256:ℤ) ∨ (-255:ℤ) ≤ az by omega) with split9|split9
                    · rcases (show dn ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ dn by omega) with split10|split10
                      · rcases (show az ≤ (-512:ℤ) ∨ (-511:ℤ) ≤ az by omega) with split11|split11
                        · rcases (show dn ≤ (-3:ℤ) ∨ (-2:ℤ) ≤ dn by omega) with split12|split12
                          · rcases (show az ≤ (-768:ℤ) ∨ (-767:ℤ) ≤ az by omega) with split13|split13
                            · rcases (show dn ≤ (-4:ℤ) ∨ (-3:ℤ) ≤ dn by omega) with split14|split14
                              · rcases (show az ≤ (-1024:ℤ) ∨ (-1023:ℤ) ≤ az by omega) with split15|split15
                                · rcases (show dn ≤ (-5:ℤ) ∨ (-4:ℤ) ≤ dn by omega) with split16|split16
                                  · rcases (show az ≤ (-1280:ℤ) ∨ (-1279:ℤ) ≤ az by omega) with split17|split17
                                    · rcases (show dn ≤ (-6:ℤ) ∨ (-5:ℤ) ≤ dn by omega) with split18|split18
                                      · rcases (show az ≤ (-1536:ℤ) ∨ (-1535:ℤ) ≤ az by omega) with split19|split19
                                        · rcases (show dn ≤ (-7:ℤ) ∨ (-6:ℤ) ≤ dn by omega) with split20|split20
                                          · rcases (show az ≤ (-1792:ℤ) ∨ (-1791:ℤ) ≤ az by omega) with split21|split21
                                            · rcases (show dn ≤ (-8:ℤ) ∨ (-7:ℤ) ≤ dn by omega) with split22|split22
                                              · rcases (show az ≤ (-2048:ℤ) ∨ (-2047:ℤ) ≤ az by omega) with split23|split23
                                                · rcases (show dn ≤ (-9:ℤ) ∨ (-8:ℤ) ≤ dn by omega) with split24|split24
                                                  · rcases (show az ≤ (-2304:ℤ) ∨ (-2303:ℤ) ≤ az by omega) with split25|split25
                                                    · rcases (show dn ≤ (-10:ℤ) ∨ (-9:ℤ) ≤ dn by omega) with split26|split26
                                                      · rcases (show az ≤ (-2560:ℤ) ∨ (-2559:ℤ) ≤ az by omega) with split27|split27
                                                        · rcases (show dn ≤ (-11:ℤ) ∨ (-10:ℤ) ≤ dn by omega) with split28|split28
                                                          · rcases (show az ≤ (-2816:ℤ) ∨ (-2815:ℤ) ≤ az by omega) with split29|split29
                                                            · rcases (show dn ≤ (-12:ℤ) ∨ (-11:ℤ) ≤ dn by omega) with split30|split30
                                                              · rcases (show az ≤ (-3072:ℤ) ∨ (-3071:ℤ) ≤ az by omega) with split31|split31
                                                                · rcases (show dn ≤ (-13:ℤ) ∨ (-12:ℤ) ≤ dn by omega) with split32|split32
                                                                  · rcases (show az ≤ (-3328:ℤ) ∨ (-3327:ℤ) ≤ az by omega) with split33|split33
                                                                    · rcases (show dn ≤ (-14:ℤ) ∨ (-13:ℤ) ≤ dn by omega) with split34|split34
                                                                      · rcases (show az ≤ (-3584:ℤ) ∨ (-3583:ℤ) ≤ az by omega) with split35|split35
                                                                        · grind
                                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32, split33, split34, split35]
                                                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32, split33, split34]
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32, split33]
                                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31]
                                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29]
                                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27]
                                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25]
                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23]
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21]
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17]
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4]
        · rcases (show az ≤ (512:ℤ) ∨ (513:ℤ) ≤ az by omega) with split4|split4
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4]
          · rcases (show dn ≤ (2:ℤ) ∨ (3:ℤ) ≤ dn by omega) with split5|split5
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5]
            · rcases (show wp ≤ (0:ℤ) ∨ (1:ℤ) ≤ wp by omega) with split6|split6
              · rcases (show Vv ≤ (0:ℤ) ∨ (1:ℤ) ≤ Vv by omega) with split7|split7
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7]
                · rcases (show az ≤ (1024:ℤ) ∨ (1025:ℤ) ≤ az by omega) with split8|split8
                  · rcases (show dn ≤ (3:ℤ) ∨ (4:ℤ) ≤ dn by omega) with split9|split9
                    · rcases (show az ≤ (768:ℤ) ∨ (769:ℤ) ≤ az by omega) with split10|split10
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                  · rcases (show dn ≤ (4:ℤ) ∨ (5:ℤ) ≤ dn by omega) with split9|split9
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                    · rcases (show e2 ≤ (1:ℤ) ∨ (2:ℤ) ≤ e2 by omega) with split10|split10
                      · rcases (show dn ≤ (5:ℤ) ∨ (6:ℤ) ≤ dn by omega) with split11|split11
                        · rcases (show az ≤ (1280:ℤ) ∨ (1281:ℤ) ≤ az by omega) with split12|split12
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                        · rcases (show az ≤ (1536:ℤ) ∨ (1537:ℤ) ≤ az by omega) with split12|split12
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                          · rcases (show dn ≤ (6:ℤ) ∨ (7:ℤ) ≤ dn by omega) with split13|split13
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                            · rcases (show az ≤ (1792:ℤ) ∨ (1793:ℤ) ≤ az by omega) with split14|split14
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                              · rcases (show dn ≤ (7:ℤ) ∨ (8:ℤ) ≤ dn by omega) with split15|split15
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                                · rcases (show az ≤ (2048:ℤ) ∨ (2049:ℤ) ≤ az by omega) with split16|split16
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                  · rcases (show dn ≤ (8:ℤ) ∨ (9:ℤ) ≤ dn by omega) with split17|split17
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17]
                                    · rcases (show az ≤ (2304:ℤ) ∨ (2305:ℤ) ≤ az by omega) with split18|split18
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                      · rcases (show dn ≤ (9:ℤ) ∨ (10:ℤ) ≤ dn by omega) with split19|split19
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                        · rcases (show az ≤ (2560:ℤ) ∨ (2561:ℤ) ≤ az by omega) with split20|split20
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                          · rcases (show dn ≤ (10:ℤ) ∨ (11:ℤ) ≤ dn by omega) with split21|split21
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21]
                                            · rcases (show az ≤ (2816:ℤ) ∨ (2817:ℤ) ≤ az by omega) with split22|split22
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                              · rcases (show dn ≤ (11:ℤ) ∨ (12:ℤ) ≤ dn by omega) with split23|split23
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23]
                                                · rcases (show az ≤ (3072:ℤ) ∨ (3073:ℤ) ≤ az by omega) with split24|split24
                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                  · rcases (show dn ≤ (12:ℤ) ∨ (13:ℤ) ≤ dn by omega) with split25|split25
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25]
                                                    · rcases (show az ≤ (3328:ℤ) ∨ (3329:ℤ) ≤ az by omega) with split26|split26
                                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                      · rcases (show dn ≤ (13:ℤ) ∨ (14:ℤ) ≤ dn by omega) with split27|split27
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27]
                                                        · rcases (show az ≤ (3584:ℤ) ∨ (3585:ℤ) ≤ az by omega) with split28|split28
                                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                          · rcases (show dn ≤ (14:ℤ) ∨ (15:ℤ) ≤ dn by omega) with split29|split29
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29]
                                                            · rcases (show az ≤ (3840:ℤ) ∨ (3841:ℤ) ≤ az by omega) with split30|split30
                                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                              · rcases (show dn ≤ (15:ℤ) ∨ (16:ℤ) ≤ dn by omega) with split31|split31
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31]
                                                                · rcases (show az ≤ (4096:ℤ) ∨ (4097:ℤ) ≤ az by omega) with split32|split32
                                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                  · rcases (show dn ≤ (16:ℤ) ∨ (17:ℤ) ≤ dn by omega) with split33|split33
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32, split33]
                                                                    · rcases (show az ≤ (4352:ℤ) ∨ (4353:ℤ) ≤ az by omega) with split34|split34
                                                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32, split33, split34]
                                                                      · rcases (show dn ≤ (17:ℤ) ∨ (18:ℤ) ≤ dn by omega) with split35|split35
                                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32, split33, split34, split35]
                                                                        · grind
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1]

private theorem transportLeaf136 {a h o g1 yd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ yd) (u2 : 18 ≤ a + zz + 4 * sc) (u3 : 2 ≤ h) (u4 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u5 : a + h = 2 * o + yy) (u6 : a = 1) (u7 : ep ≤ a + 2 * R) (u8 : fw = wp + (R - g1)) (u9 : g1 = 0) (u10 : g1 = chg) (u11 : loss = -(o + 2 * fw)) (u12 : m + 4 ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th ≤ 2 * m) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  omega

private theorem transportLeaf137 {a o g g1 P wp m zz e2 th k loss R fw x sc pb chg : ℤ} (u0 : 18 ≤ a + zz + 4 * sc) (u1 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u2 : P = e2 + 2 * wp) (u3 : a = 1) (u4 : fw = wp + (R - g1)) (u5 : g - R - pb ≤ P) (u6 : g1 = 0) (u7 : g1 = chg) (u8 : loss = -(o + 2 * fw)) (u9 : m + 4 ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : pb = 0) (u12 : sc = k + R - g1) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : th ≤ 2 * m) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  omega

private theorem transportLeaf138 {a h o g g1 P wp m yy zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ wp) (u2 : 2 * ep ≤ k) (u3 : 2 * pb - (th - ep - h) = 0) (u4 : 2 ≤ h) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : a = 1) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 0) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : m + 4 ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  omega

private theorem transportLeaf139 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ th - ep - h) (u2 : 0 ≤ yd) (u3 : 2 * ep ≤ k) (u4 : 2 * pb - (th - ep - h) = 1) (u5 : 2 ≤ h) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : a = 1) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = 0) (u13 : g1 = chg) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 0) : False := by
  omega

private theorem transportLeaf140 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg az : ℤ} (u0 : 0 ≤ m) (u1 : 0 ≤ zd) (u2 : 18 ≤ a + zz + 4 * sc) (u3 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u4 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u5 : Vv = kr - 2 * x) (u6 : a = 1) (u7 : fw = wp + (R - g1)) (u8 : g + zd ≤ wp) (u9 : g1 = 0) (u10 : g1 = chg) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 0) (u14 : m + 4 ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  rcases (show az ≤ (0:ℤ) ∨ (1:ℤ) ≤ az by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]

private theorem transportLeaf141 {a o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 18 ≤ a + zz + 4 * sc) (u3 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u4 : a = 1) (u5 : ep ≤ a + 2 * R) (u6 : fw = wp + (R - g1)) (u7 : g + zd ≤ wp) (u8 : g1 = 0) (u9 : g1 = chg) (u10 : loss = -(o + 2 * fw)) (u11 : m + 4 ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th = o + 2 * g) (u15 : th ≤ 2 * m) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf142 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ m) (u1 : 0 ≤ zd) (u2 : 18 ≤ a + zz + 4 * sc) (u3 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u4 : a = 1) (u5 : fw = wp + (R - g1)) (u6 : g + zd ≤ wp) (u7 : g1 = 0) (u8 : g1 = chg) (u9 : loss = -(o + 2 * fw)) (u10 : m + 4 ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf143 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H az : ℤ} (u0 : 0 ≤ m) (u1 : 0 ≤ zd) (u2 : 18 ≤ a + zz + 4 * sc) (u3 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u4 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u5 : Vv = kr - 2 * x) (u6 : a = 1) (u7 : fw = wp + (R - g1)) (u8 : g1 = H) (u9 : g1 = chg + H) (u10 : k = 2 * kr) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : m + 4 ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  rcases (show Vv ≤ (0:ℤ) ∨ (1:ℤ) ≤ Vv by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]
  · rcases (show zd ≤ (0:ℤ) ∨ (1:ℤ) ≤ zd by omega) with split1|split1
    · rcases (show x ≤ (0:ℤ) ∨ (1:ℤ) ≤ x by omega) with split2|split2
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2]
      · rcases (show az ≤ (0:ℤ) ∨ (1:ℤ) ≤ az by omega) with split3|split3
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1]

private theorem transportLeaf144 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u5 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u6 : Vv = kr - 2 * x) (u7 : a = 1) (u8 : az = 64 * rho) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 = H) (u12 : g1 = chg + H) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : m + 4 ≤ 2 * th) (u17 : o = 2 * e2 + zz) (u18 : sc = k + R - g1) (u19 : th = o + 2 * g) (u20 : wp = g + zd) (u21 : x = e2 + wp) (u22 : zz = 1) : False := by
  rcases (show x ≤ (0:ℤ) ∨ (1:ℤ) ≤ x by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0]
  · rcases (show rho ≤ (0:ℤ) ∨ (1:ℤ) ≤ rho by omega) with split1|split1
    · rcases (show Vv ≤ (0:ℤ) ∨ (1:ℤ) ≤ Vv by omega) with split2|split2
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1]

private theorem transportLeaf145 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H az rho : ℤ} (u0 : 0 ≤ zd) (u1 : 18 ≤ a + zz + 4 * sc) (u2 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u3 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u4 : H = 1024) (u5 : Vv = kr - 2 * x) (u6 : a = 1) (u7 : az = 64 * rho) (u8 : fw = wp + (R - g1)) (u9 : g1 - H ≤ chg) (u10 : g1 = H) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : m + 4 ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g + zd) (u20 : x = e2 + wp) (u21 : zz = 1) : False := by
  rcases (show rho ≤ (4:ℤ) ∨ (5:ℤ) ≤ rho by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, split0]
  · rcases (show R ≤ (-307:ℤ) ∨ (-306:ℤ) ≤ R by omega) with split1|split1
    · rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split2|split2
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, split0, split1, split2]
      · rcases (show R ≤ (-341:ℤ) ∨ (-340:ℤ) ≤ R by omega) with split3|split3
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, split0, split1, split2, split3]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, split0, split1, split2, split3]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, split0, split1]

private theorem transportLeaf146 {o g1 yd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * ep ≤ k) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u6 : H = 1024) (u7 : fw = wp + (R - g1)) (u8 : g1 - H ≤ chg) (u9 : g1 = H) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf147 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * ep ≤ k) (u5 : 2 ≤ h) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf148 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ yd) (u3 : 2 * ep ≤ k) (u4 : 2 ≤ h) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u6 : H = 1024) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : a = 1) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m + 4 ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf149 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 2 ≤ h) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m + 4 ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf150 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 1) (u6 : 2 ≤ h) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m + 4 ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf151 {a h o g g1 yd zd wp yy zz e2 k loss R fw x sc chg H : ℤ} (u0 : 0 ≤ o) (u1 : 0 ≤ yd) (u2 : 18 ≤ a + zz + 4 * sc) (u3 : 2 ≤ h) (u4 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u5 : H = 1024) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g + zd = g1 + yd) (u9 : g + zd ≤ wp) (u10 : g1 - H ≤ chg) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 0) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf152 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ yd) (u2 : 0 ≤ zd) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 2 ≤ h) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u6 : H = 1024) (u7 : a + h = 2 * o + yy) (u8 : a = 1) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 - H ≤ chg) (u14 : g1 = H) (u15 : loss = -(o + 2 * fw)) (u16 : loss ≤ 2 * m - th) (u17 : o = 2 * e2 + zz) (u18 : sc = k + R - g1) (u19 : th = o + 2 * g) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf153 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc chg H : ℤ} (u0 : 0 ≤ yd) (u1 : 0 ≤ zd) (u2 : 18 ≤ a + zz + 4 * sc) (u3 : 2 ≤ h) (u4 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u5 : H = 1024) (u6 : a + h = 2 * o + yy) (u7 : a = 1) (u8 : fw = wp + (R - g1)) (u9 : g + zd = g1 + yd) (u10 : g + zd ≤ wp) (u11 : g1 - H ≤ chg) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m + 4 ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf154 {a h o g g1 zd wp yy zz e2 k loss R fw x sc chg H : ℤ} (u0 : 0 ≤ g) (u1 : 0 ≤ o) (u2 : 0 ≤ zd) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 2 * H ≤ g1) (u5 : 2 ≤ h) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g1 = chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf155 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ zd) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : 2 ≤ h) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : a = 1) (u11 : ep ≤ th - m) (u12 : fw = wp + (R - g1)) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : o = 2 * e2 + zz) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf156 {a o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 2 * H ≤ g1) (u3 : 2 * ep ≤ k) (u4 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u5 : H = 1024) (u6 : a = 1) (u7 : fw = wp + (R - g1)) (u8 : g1 = chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : m + 4 ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf157 {o g1 yd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : fw = wp + (R - g1)) (u9 : g1 = chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf158 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : 2 ≤ h) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf159 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : 2 ≤ h) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : m + 4 ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf160 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 2 ≤ h) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = chg) (u14 : loss = -(o + 2 * fw)) (u15 : m + 4 ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf161 {h o g g1 yd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 2 ≤ h) (u8 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u9 : H = 1024) (u10 : P = e2 + 2 * wp) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = chg) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : wp = g1 + yd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf162 {a h o g g1 zd wp yy zz e2 k loss R fw x sc chg H : ℤ} (u0 : 0 ≤ g) (u1 : 0 ≤ o) (u2 : 0 ≤ zd) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 2 * H ≤ g1) (u5 : 2 ≤ h) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 0) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf163 {a h o g1 P wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ o) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : 2 ≤ h) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : ep ≤ a + 2 * R) (u11 : ep ≤ th - m) (u12 : fw = wp + (R - g1)) (u13 : g1 = chg) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : o = 2 * e2 + zz) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf164 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ yd) (u2 : 0 ≤ zd) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : 2 ≤ h) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : m + 4 ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf165 {o g1 P wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf166 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ zd) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 2 * H ≤ g1) (u5 : 2 ≤ h) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 - H ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : m + 4 ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf167 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg H blocks : ℤ} (u0 : 0 ≤ zd) (u1 : 18 ≤ a + zz + 4 * sc) (u2 : 2 * H ≤ g1) (u3 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u4 : H = 1024) (u5 : a = 1) (u6 : chg = 2048 * blocks) (u7 : fw = wp + (R - g1)) (u8 : g1 = chg + H) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : m + 4 ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  omega

private theorem transportLeaf168 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : 2 ≤ h) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf169 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : 2 ≤ h) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : m + 4 ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf170 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 2 ≤ h) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m + 4 ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf171 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 1) (u6 : 2 ≤ h) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m + 4 ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf172 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g + zd ≤ wp) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf173 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ yd) (u2 : 0 ≤ zd) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : 2 ≤ h) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : a + h = 2 * o + yy) (u9 : a = 1) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m + 4 ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf174 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ g) (u3 : 0 ≤ g1) (u4 : 0 ≤ m) (u5 : 0 ≤ zd) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g1 = chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf175 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g1) (u2 : 0 ≤ zd) (u3 : 2 * ep - 2 ≤ k) (u4 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u5 : ep ≤ th - m) (u6 : fw = wp + (R - g1)) (u7 : g1 = chg) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th + 2) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf176 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ g) (u3 : 0 ≤ zd) (u4 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u5 : a + h = 2 * o + yy) (u6 : fw = wp + (R - g1)) (u7 : g1 = 0) (u8 : g1 = chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th + 2) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th - m - 1 - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  omega

private theorem transportLeaf177 {a h o g1 P wp m yy zz e2 k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ m) (u5 : 2 * ep - 2 ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g1 = 0) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2) (u14 : o = 2 * e2 + zz) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 0) : False := by
  omega

private theorem transportLeaf178 {a h o g1 P wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ m) (u4 : 2 * ep - 2 ≤ k) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : ep - 1 ≤ a + 2 * R) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 = 0) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  omega

private theorem transportLeaf179 {a o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 0 ≤ m) (u3 : 2 * ep - 2 ≤ k) (u4 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u5 : P = e2 + 2 * wp) (u6 : fw = wp + (R - g1)) (u7 : g - 1 - R - pb ≤ P) (u8 : g1 = 0) (u9 : g1 = chg) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : pb = 0) (u14 : th - m - 1 - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  omega

private theorem transportLeaf180 {a h o g g1 P wp m yy zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ m) (u4 : 0 ≤ th - ep - h - 1) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 0) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = 0) (u13 : g1 = chg) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  omega

private theorem transportLeaf181 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ th - ep - h - 1) (u4 : 0 ≤ yd) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 1) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = 0) (u13 : g1 = chg) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 0) : False := by
  omega

private theorem transportLeaf182 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ P) (u3 : 0 ≤ g1) (u4 : 0 ≤ m) (u5 : 0 ≤ zd) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf183 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g1) (u2 : 0 ≤ zd) (u3 : 2 * ep - 2 ≤ k) (u4 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u5 : ep ≤ th - m) (u6 : fw = wp + (R - g1)) (u7 : g + zd ≤ wp) (u8 : g1 = chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th + 2) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th = o + 2 * g) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf184 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ g) (u3 : 0 ≤ zd) (u4 : 2 * ep - 2 ≤ k) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g + zd ≤ wp) (u9 : g1 = 0) (u10 : g1 = chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th + 2) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th - m - 1 - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  omega

private theorem transportLeaf185 {a h o g1 P wp m yy zz e2 k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ m) (u5 : 2 * ep - 2 ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g1 = H) (u11 : g1 = chg + H) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2) (u14 : o = 2 * e2 + zz) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  omega

private theorem transportLeaf186 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 2 * ep - 2 ≤ k) (u3 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u4 : ep ≤ th - m) (u5 : fw = wp + (R - g1)) (u6 : g1 = H) (u7 : g1 = chg + H) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th + 2) (u10 : o = 2 * e2 + zz) (u11 : th = o + 2 * g) (u12 : th ≤ 2 * m) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  omega

private theorem transportLeaf187 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc pb chg H az rho : ℤ} (u0 : -10 ≤ a + zz + 4 * sc) (u1 : 0 ≤ a) (u2 : 0 ≤ zd) (u3 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u4 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u5 : H = 1024) (u6 : P = e2 + 2 * wp) (u7 : Vv = kr - 2 * x) (u8 : az = 64 * rho) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 - H ≤ chg) (u12 : g1 = H) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th + 2) (u16 : m ≤ 2 * th) (u17 : o = 2 * e2 + zz) (u18 : pb = 0) (u19 : sc = k + R - g1) (u20 : th - m - 1 - a = 2 * R) (u21 : th = o + 2 * g) (u22 : wp = g + zd) (u23 : x = e2 + wp) (u24 : zz = 1) : False := by
  rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]
  · rcases (show th ≤ (682:ℤ) ∨ (683:ℤ) ≤ th by omega) with split1|split1
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1]

private theorem transportLeaf188 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az rho : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ a) (u4 : 0 ≤ th - ep - h - 1) (u5 : 0 ≤ zd) (u6 : 2 * pb - (th - ep - h - 1) = 0) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u8 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u9 : H = 1024) (u10 : P = e2 + 2 * wp) (u11 : Vv = kr - 2 * x) (u12 : az = 64 * rho) (u13 : fw = wp + (R - g1)) (u14 : g - 1 - R - pb ≤ P) (u15 : g1 - H ≤ chg) (u16 : g1 = H) (u17 : k = 2 * kr) (u18 : loss = -(o + 2 * fw)) (u19 : loss ≤ 2 * m - th + 2) (u20 : o = 2 * e2 + zz) (u21 : sc = k + R - g1) (u22 : th - m - 1 - a = 2 * R) (u23 : th = o + 2 * g) (u24 : wp = g + zd) (u25 : x = e2 + wp) (u26 : zz = 1) : False := by
  rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0]
  · rcases (show ep ≤ (682:ℤ) ∨ (683:ℤ) ≤ ep by omega) with split1|split1
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1]

private theorem transportLeaf189 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az rho : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ a) (u4 : 0 ≤ th - ep - h - 1) (u5 : 0 ≤ zd) (u6 : 2 * pb - (th - ep - h - 1) = 1) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u8 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u9 : H = 1024) (u10 : P = e2 + 2 * wp) (u11 : Vv = kr - 2 * x) (u12 : az = 64 * rho) (u13 : fw = wp + (R - g1)) (u14 : g - 1 - R - pb ≤ P) (u15 : g1 - H ≤ chg) (u16 : g1 = H) (u17 : k = 2 * kr) (u18 : loss = -(o + 2 * fw)) (u19 : loss ≤ 2 * m - th + 2) (u20 : o = 2 * e2 + zz) (u21 : sc = k + R - g1) (u22 : th - m - 1 - a = 2 * R) (u23 : th = o + 2 * g) (u24 : wp = g + zd) (u25 : x = e2 + wp) (u26 : zz = 1) : False := by
  rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0]
  · rcases (show pb ≤ (0:ℤ) ∨ (1:ℤ) ≤ pb by omega) with split1|split1
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1]

private theorem transportLeaf190 {a h o g1 yd wp yy zz e2 k loss R fw x sc chg H : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ a) (u3 : 0 ≤ yd) (u4 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u5 : H = 1024) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g1 - H ≤ chg) (u9 : g1 = H) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf191 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 2 * ep - 2 ≤ k) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u6 : H = 1024) (u7 : a + h = 2 * o + yy) (u8 : ep - 1 ≤ a + 2 * R) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 - H ≤ chg) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf192 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 2 * ep - 2 ≤ k) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u6 : H = 1024) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 - H ≤ chg) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf193 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 2 * ep - 2 ≤ k) (u5 : 2 * pb - (th - ep - h - 1) = 0) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf194 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 2 * ep - 2 ≤ k) (u5 : 2 * pb - (th - ep - h - 1) = 1) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf195 {o g g1 yd zd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ m) (u3 : 0 ≤ yd) (u4 : 2 * ep - 2 ≤ k) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u6 : H = 1024) (u7 : fw = wp + (R - g1)) (u8 : g + zd = g1 + yd) (u9 : g + zd ≤ wp) (u10 : g1 - H ≤ chg) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2) (u14 : o = 2 * e2 + zz) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf196 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ a) (u4 : 0 ≤ yd) (u5 : 0 ≤ zd) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 - H ≤ chg) (u14 : g1 = H) (u15 : loss = -(o + 2 * fw)) (u16 : loss ≤ 2 * m - th + 2) (u17 : o = 2 * e2 + zz) (u18 : sc = k + R - g1) (u19 : th = o + 2 * g) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf197 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 2 * ep - 2 ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 - H ≤ chg) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf198 {o g g1 zd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ g) (u3 : 0 ≤ m) (u4 : 0 ≤ zd) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : fw = wp + (R - g1)) (u10 : g1 = chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2) (u13 : o = 2 * e2 + zz) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf199 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ a) (u4 : 0 ≤ g) (u5 : 0 ≤ zd) (u6 : 2 * H ≤ g1) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : a + h = 2 * o + yy) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf200 {o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 2 * H ≤ g1) (u3 : 2 * ep - 2 ≤ k) (u4 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u5 : H = 1024) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : g - 1 - R - pb ≤ P) (u9 : g1 = chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th + 2) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf201 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ zd) (u3 : 2 * H ≤ g1) (u4 : 2 * ep - 2 ≤ k) (u5 : 2 * pb - (th - ep - h - 1) = 0) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf202 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ zd) (u3 : 2 * H ≤ g1) (u4 : 2 * ep - 2 ≤ k) (u5 : 2 * pb - (th - ep - h - 1) = 1) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf203 {a h o g1 yd wp m yy zz e2 k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ m) (u4 : 0 ≤ yd) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2) (u14 : o = 2 * e2 + zz) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf204 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep - 2 ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : a + h = 2 * o + yy) (u9 : ep - 1 ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf205 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep - 2 ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf206 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ yd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 0) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - 1 - R - pb ≤ P) (u13 : g1 = chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf207 {h o g g1 yd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ m) (u4 : 0 ≤ yd) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : 2 * pb - (th - ep - h - 1) = 1) (u8 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u9 : H = 1024) (u10 : P = e2 + 2 * wp) (u11 : fw = wp + (R - g1)) (u12 : g - 1 - R - pb ≤ P) (u13 : g1 = chg) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : wp = g1 + yd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf208 {a h o g g1 zd wp yy zz e2 k loss R fw x sc chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : -10 ≤ a + zz + 4 * sc) (u3 : 0 ≤ g) (u4 : 0 ≤ zd) (u5 : 2 * H ≤ g1) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf209 {a h o g1 P wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 2 * H ≤ g1) (u5 : 2 * ep - 2 ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : ep - 1 ≤ a + 2 * R) (u11 : ep ≤ th - m) (u12 : fw = wp + (R - g1)) (u13 : g1 = chg) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th + 2) (u16 : o = 2 * e2 + zz) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf210 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep - 2 ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf211 {a h o g1 P wp m yy zz e2 k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ m) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2) (u15 : o = 2 * e2 + zz) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf212 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 2 * H ≤ g1) (u3 : 2 * ep - 2 ≤ k) (u4 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u5 : H = 1024) (u6 : ep ≤ th - m) (u7 : fw = wp + (R - g1)) (u8 : g1 - H ≤ chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th + 2) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf213 {a o g g1 zd P wp m zz e2 th k loss R fw x sc pb chg H blocks : ℤ} (u0 : -10 ≤ a + zz + 4 * sc) (u1 : 0 ≤ zd) (u2 : 2 * H ≤ g1) (u3 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u4 : H = 1024) (u5 : P = e2 + 2 * wp) (u6 : chg = 2048 * blocks) (u7 : fw = wp + (R - g1)) (u8 : g - 1 - R - pb ≤ P) (u9 : g1 = chg + H) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th + 2) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : sc = k + R - g1) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : zz = 1) : False := by
  omega

private theorem transportLeaf214 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H blocks : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ zd) (u3 : 2 * H ≤ g1) (u4 : 2 * ep - 2 ≤ k) (u5 : 2 * pb - (th - ep - h - 1) = 0) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : chg = 2048 * blocks) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = chg + H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : zz = 1) : False := by
  omega

private theorem transportLeaf215 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H blocks : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ th - ep - h - 1) (u3 : 0 ≤ zd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 1) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : P = e2 + 2 * wp) (u10 : chg = 2048 * blocks) (u11 : fw = wp + (R - g1)) (u12 : g - 1 - R - pb ≤ P) (u13 : g1 = chg + H) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th + 2) (u16 : o = 2 * e2 + zz) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : zz = 1) : False := by
  omega

private theorem transportLeaf216 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep - 2 ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : a + h = 2 * o + yy) (u9 : ep - 1 ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf217 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep - 2 ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf218 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 0) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - 1 - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf219 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 1) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - 1 - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf220 {o g1 P wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ m) (u4 : 2 * H ≤ g1) (u5 : 2 * ep - 2 ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2) (u13 : o = 2 * e2 + zz) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf221 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ zd) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : ep ≤ th - m) (u12 : fw = wp + (R - g1)) (u13 : g + zd ≤ wp) (u14 : g1 - H ≤ chg) (u15 : loss = -(o + 2 * fw)) (u16 : loss ≤ 2 * m - th + 2) (u17 : o = 2 * e2 + zz) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf222 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf223 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g1) (u2 : 0 ≤ m) (u3 : 0 ≤ zd) (u4 : 2 * ep - 2 ≤ k) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u6 : fw = wp + (R - g1)) (u7 : g1 = chg) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf224 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ g) (u3 : 0 ≤ m) (u4 : 0 ≤ zd) (u5 : 2 * ep - 2 ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g1 = 0) (u10 : g1 = chg) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - 1 - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  omega

private theorem transportLeaf225 {a h o g1 P wp m yy zz e2 k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ g1) (u5 : 0 ≤ m) (u6 : 2 * ep - 2 ≤ k) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2) (u14 : o = 2 * e2 + zz) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 0) : False := by
  omega

private theorem transportLeaf226 {a h o g1 P wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 2 * ep - 2 ≤ k) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : ep - 1 ≤ a + 2 * R) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 = 0) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  omega

private theorem transportLeaf227 {o g g1 yd P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ m) (u3 : 0 ≤ yd) (u4 : 2 * ep - 2 ≤ k) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : g - 1 - R - pb ≤ P) (u9 : g1 = 0) (u10 : g1 = chg) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : th = o + 2 * g) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  omega

private theorem transportLeaf228 {h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ P) (u4 : 0 ≤ m) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 0) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 = 0) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  omega

private theorem transportLeaf229 {h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ m) (u4 : 0 ≤ wp) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 1) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 = 0) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  omega

private theorem transportLeaf230 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g1) (u2 : 0 ≤ m) (u3 : 0 ≤ zd) (u4 : 2 * ep - 2 ≤ k) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u6 : fw = wp + (R - g1)) (u7 : g + zd ≤ wp) (u8 : g1 = chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th = o + 2 * g) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf231 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ g) (u3 : 0 ≤ m) (u4 : 0 ≤ zd) (u5 : 2 * ep - 2 ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g + zd ≤ wp) (u10 : g1 = 0) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th - m - 1 - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  omega

private theorem transportLeaf232 {a h o g1 P wp m yy zz e2 k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ m) (u5 : 2 * ep - 2 ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2) (u14 : o = 2 * e2 + zz) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  omega

private theorem transportLeaf233 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 2 * ep - 2 ≤ k) (u3 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u4 : ep ≤ th - m) (u5 : fw = wp + (R - g1)) (u6 : g1 - H ≤ chg) (u7 : g1 = H) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th + 2) (u10 : o = 2 * e2 + zz) (u11 : th = o + 2 * g) (u12 : th ≤ 2 * m) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  omega

private theorem transportLeaf234 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az rho : ℤ} (u0 : -11 ≤ a + zz + 4 * sc) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 2 * ep - 2 ≤ k) (u4 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u5 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u6 : H = 1024) (u7 : P = e2 + 2 * wp) (u8 : Vv = kr - 2 * x) (u9 : az = 64 * rho) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = H) (u13 : g1 = chg + H) (u14 : k = 2 * kr) (u15 : loss = -(o + 2 * fw)) (u16 : loss ≤ 2 * m - th + 2) (u17 : m ≤ 2 * th) (u18 : o = 2 * e2 + zz) (u19 : pb = 0) (u20 : sc = k + R - g1) (u21 : th - m - 1 - a = 2 * R) (u22 : th = o + 2 * g) (u23 : x = e2 + wp) (u24 : zd = 0) (u25 : zz = 1) : False := by
  rcases (show R ≤ (-266:ℤ) ∨ (-265:ℤ) ≤ R by omega) with split0|split0
  · rcases (show x ≤ (340:ℤ) ∨ (341:ℤ) ≤ x by omega) with split1|split1
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0, split1]
    · rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split2|split2
      · rcases (show Vv ≤ (-51:ℤ) ∨ (-50:ℤ) ≤ Vv by omega) with split3|split3
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0, split1, split2, split3]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0, split1, split2, split3]
      · rcases (show R ≤ (-343:ℤ) ∨ (-342:ℤ) ≤ R by omega) with split3|split3
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0, split1, split2, split3]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0, split1, split2, split3]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0]

private theorem transportLeaf235 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az rho : ℤ} (u0 : -1 ≤ h) (u1 : -11 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ a) (u4 : 0 ≤ th - ep - h - 1) (u5 : 0 ≤ zd) (u6 : 2 * pb - (th - ep - h - 1) = 0) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u8 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u9 : H = 1024) (u10 : P = e2 + 2 * wp) (u11 : Vv = kr - 2 * x) (u12 : az = 64 * rho) (u13 : fw = wp + (R - g1)) (u14 : g - 1 - R - pb ≤ P) (u15 : g1 - H ≤ chg) (u16 : g1 = H) (u17 : k = 2 * kr) (u18 : loss = -(o + 2 * fw)) (u19 : loss ≤ 2 * m - th + 2) (u20 : o = 2 * e2 + zz) (u21 : sc = k + R - g1) (u22 : th - m - 1 - a = 2 * R) (u23 : th = o + 2 * g) (u24 : wp = g + zd) (u25 : x = e2 + wp) (u26 : zz = 1) : False := by
  rcases (show x ≤ (340:ℤ) ∨ (341:ℤ) ≤ x by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0]
  · rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split1|split1
    · rcases (show Vv ≤ (-51:ℤ) ∨ (-50:ℤ) ≤ Vv by omega) with split2|split2
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1, split2]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1, split2]
    · rcases (show ep ≤ (682:ℤ) ∨ (683:ℤ) ≤ ep by omega) with split2|split2
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1, split2]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1, split2]

private theorem transportLeaf236 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az rho : ℤ} (u0 : -1 ≤ h) (u1 : -11 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ a) (u4 : 0 ≤ th - ep - h - 1) (u5 : 0 ≤ zd) (u6 : 2 * pb - (th - ep - h - 1) = 1) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u8 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u9 : H = 1024) (u10 : P = e2 + 2 * wp) (u11 : Vv = kr - 2 * x) (u12 : az = 64 * rho) (u13 : fw = wp + (R - g1)) (u14 : g - 1 - R - pb ≤ P) (u15 : g1 - H ≤ chg) (u16 : g1 = H) (u17 : k = 2 * kr) (u18 : loss = -(o + 2 * fw)) (u19 : loss ≤ 2 * m - th + 2) (u20 : o = 2 * e2 + zz) (u21 : sc = k + R - g1) (u22 : th - m - 1 - a = 2 * R) (u23 : th = o + 2 * g) (u24 : wp = g + zd) (u25 : x = e2 + wp) (u26 : zz = 1) : False := by
  rcases (show pb ≤ (0:ℤ) ∨ (1:ℤ) ≤ pb by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0]
  · rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split1|split1
    · rcases (show Vv ≤ (-51:ℤ) ∨ (-50:ℤ) ≤ Vv by omega) with split2|split2
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1, split2]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1, split2]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1]

private theorem transportLeaf237 {o g1 yd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ m) (u3 : 0 ≤ yd) (u4 : 2 * ep - 2 ≤ k) (u5 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u6 : H = 1024) (u7 : fw = wp + (R - g1)) (u8 : g1 - H ≤ chg) (u9 : g1 = H) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2) (u12 : o = 2 * e2 + zz) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf238 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 2 * ep - 2 ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 - H ≤ chg) (u14 : g1 = H) (u15 : loss = -(o + 2 * fw)) (u16 : loss ≤ 2 * m - th + 2) (u17 : o = 2 * e2 + zz) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf239 {a h o g1 P wp m yy zz e2 k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ m) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2) (u15 : o = 2 * e2 + zz) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf240 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ g) (u3 : 0 ≤ zd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep - 2 ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : a + h = 2 * o + yy) (u9 : ep - 1 ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf241 {o g1 yd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ m) (u3 : 0 ≤ yd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep - 2 ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : fw = wp + (R - g1)) (u9 : g1 = chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2) (u12 : o = 2 * e2 + zz) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf242 {a h o g g1 zd wp m yy zz e2 k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ g) (u4 : 0 ≤ m) (u5 : 0 ≤ zd) (u6 : 2 * H ≤ g1) (u7 : 2 * ep - 2 ≤ k) (u8 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u9 : H = 1024) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g + zd ≤ wp) (u13 : g1 = chg) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2) (u16 : o = 2 * e2 + zz) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf243 {a o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H blocks : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 2 * H ≤ g1) (u3 : 2 * ep - 2 ≤ k) (u4 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u5 : H = 1024) (u6 : P = e2 + 2 * wp) (u7 : chg = 2048 * blocks) (u8 : fw = wp + (R - g1)) (u9 : g - 1 - R - pb ≤ P) (u10 : g1 = chg + H) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th + 2) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : th - m - 1 - a = 2 * R) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zd = 0) (u20 : zz = 1) : False := by
  omega

private theorem transportLeaf244 {a h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H blocks : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 2 * H ≤ g1) (u4 : 2 * ep - 2 ≤ k) (u5 : 2 * pb - (th - ep - h - 1) = 0) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : chg = 2048 * blocks) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = chg + H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : zd = 0) (u21 : zz = 1) : False := by
  omega

private theorem transportLeaf245 {a h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H blocks : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 2 * H ≤ g1) (u4 : 2 * ep - 2 ≤ k) (u5 : 2 * pb - (th - ep - h - 1) = 1) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : chg = 2048 * blocks) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = chg + H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : zd = 0) (u21 : zz = 1) : False := by
  omega

private theorem transportLeaf246 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ zd) (u4 : 2 * H ≤ g1) (u5 : 2 * ep - 2 ≤ k) (u6 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u7 : H = 1024) (u8 : P = e2 + 2 * wp) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g + zd ≤ wp) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf247 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R)) (u8 : H = 1024) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem lossIFixed10R25_exterior_int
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
    (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 0 ∧ zz = 1) ∨ (g1 = H ∧ zd = 0 ∧ zz = 0) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 0)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) (rho dn blocks : ℤ) (hfixed : H = 1024) (haz : az = 64 * rho) (hden : zd = 1024 * dn) (hch : chg = 2048 * blocks) (hpar : g1 = chg ∨ g1 = chg + H) :
    24 * (g1 - R) ≤ 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) := by
  by_contra! bad
  have badI : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩ | ⟨hg1c3x0,hg1c3x1,hg1c3x2⟩
  · rcases hpar with hpar0x0 | hpar1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf0 hep0 hg hg1_0 hm ho hzd hdl badI hpeq hpar0x0 hloss hsc0x1 hsf hcr0x0 hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf1 hep0 hg hg1_0 ho hzd hdl badI hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hwr hcr0x0 hDeq hg1c0x1
          · exact transportLeaf2 hep0 hg hh hzd hdl badI hff hpeq hg1c0x0 hpar0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf3 hep0 hg1_0 hm ho hwp hdl badI hpeq hpar0x0 hloss hsc0x1 hsf hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf4 hep0 hg1_0 hh ho hyd hdl badI hff hpe0x1 hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c0x1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf5 hep0 hg ho hwp hdl badI hcf hpeq hmp hg1c0x0 hpar0x0 hloss hsc1x1 hsf hpb0x1 hwr hDeq hg1c0x1
            · exact transportLeaf6 hep0 hh ho hpb1x0 hwp hdl hpb1x1 badI hcf hpeq hmp hg1c0x0 hpar0x0 hloss hsc1x1 hsf hwr hDeq hg1c0x1
            · exact transportLeaf7 hep0 hg hg1_0 hh ho hyd hdl hpb2x1 badI hcf hpeq hmp hpar0x0 hloss hsc1x1 hsf hwr hcr1x0 hDeq hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf8 hep0 hP hg1_0 hm ho hdl badI hcf hpeq hpar0x0 hloss hsc0x1 hsf hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf9 hep0 hP hg1_0 ho hzd hdl badI hcf hpe0x0 hpeq hcr2x1 hpar0x0 hloss hsc1x1 hsf hwr hDeq hg1c0x1
          · exact transportLeaf10 hep0 hg hh ho hzd hdl badI hff hcr2x1 hg1c0x0 hpar0x0 hsc1x1 hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
    · exact transportLeaf11 hchg hH hg1c0x0 hpar1x0
  · rcases hpar with hpar0x0 | hpar1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf12 hep0 hg hg1_0 hm ho hzd hdl badI hpeq hpar0x0 hloss hsc0x1 hsf hcr0x0 hDeq hg1c1x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf13 hep0 hg1_0 hzd hdl badI hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hwr hsc1x0 hcr0x0 hDeq hg1c1x1
          · exact transportLeaf14 hep0 hg hh hzd hdl badI hratio hVeq hff haz hg1c1x0 hpar0x0 hdeq hsc1x1 hmcap hsf hSeq hpe1x0 hwr hsc1x0 hcr0x0 hDeq hyy1 hg1c1x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf15 hep0 hm ho hyd hdl badI hpeq hg1c1x0 hpar0x0 hloss hsc0x1 hsf hcr1x0 hDeq hg1c1x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf16 hep0 hh ho hwp hdl badI hratio hVeq hff hpe0x1 hpe0x0 hg1c1x0 hpar0x0 hdeq hsc1x1 hsf hSeq hwr hsc1x0 hDeq hyy1 hden hg1c1x1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf17 hep0 ha hdl badI hcf hpeq hmp hg1c1x0 hpar0x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hsc1x0 hDeq hg1c1x1
            · exact transportLeaf18 hep0 ha hh hdl hpb1x1 badI hcf hpeq hmp hg1c1x0 hpar0x0 hloss hmcap hsf hpe1x0 hwr hsc1x0 hDeq hg1c1x1
            · exact transportLeaf19 hep0 hh ho hyy0 hdl hpb2x1 badI hcf hff hmp hg1c1x0 hpar0x0 hsc1x1 hmcap hsf hpe1x0 hwr hsc1x0 hDeq hg1c1x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf20 hep0 hg1_0 hm hzd hdl hsc0x0 badI hpeq hcr2x1 hpar0x0 hloss hsc0x1 hsf hwr hDeq hg1c1x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf21 hep0 hm hzd hdl badI hpe0x0 hpeq hcr2x1 hg1c1x0 hpar0x0 hloss hsc1x1 hsf hwr hDeq hg1c1x1
          · exact transportLeaf22 hep0 hg hh hzd hdl badI hratio hVeq hff haz hpeq hcr2x1 hg1c1x0 hpar0x0 hdeq hloss hmcap hsf hSeq hpe1x0 hwr hsc1x0 hDeq hyy1 hg1c1x1
    · exact transportLeaf11 hchg hH hg1c1x0 hpar1x0
  · rcases hpar with hpar0x0 | hpar1x0
    · exact transportLeaf23 hfixed hch hg1c2x0 hpar0x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf24 hep0 hg hm ho hzd hdl badI hpeq hchgLo hg1c2x0 hloss hsc0x1 hsf hcr0x0 hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf25 hep0 hg ho hzd hdl badI hpe0x0 hpeq hchgLo hg1c2x0 hloss hsc1x1 hsf hwr hcr0x0 hDeq hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf26 hep0 ha hdl badI hratio hfixed hcf hVeq haz hpeq hmp hg1c2x0 hpar1x0 hdeq hloss hsc1x1 hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x1 hg1c2x2
            · exact transportLeaf27 hep0 ha hh hdl hpb1x1 badI hratio hfixed hcf hVeq haz hpeq hmp hchgLo hg1c2x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x1 hg1c2x2
            · exact transportLeaf28 hep0 ha hh hpb2x0 hzd hdl hpb2x1 badI hratio hfixed hcf hVeq haz hpeq hmp hchgLo hg1c2x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf29 hep0 hm ho hyd hdl badI hfixed hpeq hchgLo hg1c2x0 hloss hsc0x1 hsf hcr1x0 hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf30 hep0 hchg hh ho hyd hdl badI hfixed hff hpe0x1 hpe0x0 hpeq hg1c2x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf31 hep0 hh ho hyd hdl badI hfixed hcf hff hpeq hmp hchgLo hg1c2x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf32 hep0 hh ho hyd hdl hpb1x1 badI hfixed hcf hff hpeq hmp hchgLo hg1c2x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf33 hep0 hh ho hyd hdl hpb2x1 badI hfixed hcf hff hpeq hmp hchgLo hg1c2x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf34 hep0 hP hm ho hdl badI hcf hpeq hchgLo hg1c2x0 hloss hsc0x1 hsf hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf35 hep0 hg ho hzd hdl badI hpe0x0 hpeq hcr2x1 hchgLo hg1c2x0 hloss hsc1x1 hsf hwr hDeq hg1c2x2
          · exact transportLeaf36 hep0 hh ho hyd hzd hdl badI hfixed hff hpeq hcr2x0 hcr2x1 hchgLo hg1c2x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c2x2
  · rcases hpar with hpar0x0 | hpar1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf37 hep0 hg hm ho hzd hg1c3x0 hdl badI hfixed hpeq hpar0x0 hloss hsc0x1 hsf hcr0x0 hDeq hg1c3x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf38 hep0 hg ho hzd hg1c3x0 hdl badI hfixed hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hwr hcr0x0 hDeq hg1c3x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf39 hep0 hzd hg1c3x0 hdl badI hfixed hcf hpeq hmp hpar0x0 hloss hsc1x1 hmcap hsf hpb0x1 hwr hcr0x0 hDeq hg1c3x2
            · exact transportLeaf40 hep0 hh hzd hg1c3x0 hdl hpb1x1 badI hfixed hcf hpeq hmp hpar0x0 hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c3x2
            · exact transportLeaf41 hep0 hh hzd hg1c3x0 hdl hpb2x1 badI hfixed hcf hpeq hmp hpar0x0 hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c3x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf42 hep0 hm ho hyd hg1c3x0 hdl badI hfixed hpeq hpar0x0 hloss hsc0x1 hsf hcr1x0 hDeq hg1c3x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf43 hep0 hh ho hyd hg1c3x0 hdl badI hfixed hff hpe0x1 hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c3x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf44 hep0 hh ho hyd hg1c3x0 hdl badI hfixed hcf hff hpeq hmp hpar0x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c3x2
            · exact transportLeaf45 hep0 hh ho hyd hg1c3x0 hdl hpb1x1 badI hfixed hcf hff hpeq hmp hpar0x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c3x2
            · exact transportLeaf46 hep0 hh hm ho hyd hg1c3x0 hdl hpb2x1 badI hfixed hcf hpeq hmp hpar0x0 hloss hsf hwr hcr1x0 hDeq hg1c3x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf47 hep0 hg hm ho hzd hg1c3x0 hdl badI hfixed hpeq hcr2x1 hpar0x0 hloss hsc0x1 hsf hDeq hg1c3x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf48 hep0 hg ho hzd hg1c3x0 hdl badI hfixed hpe0x0 hpeq hcr2x1 hpar0x0 hloss hsc1x1 hsf hwr hDeq hg1c3x2
          · exact transportLeaf49 hep0 hh hyd hzd hg1c3x0 hdl badI hfixed hff hpeq hcr2x0 hcr2x1 hpar0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c3x2
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf50 hep0 hg hm ho hzd hg1c3x0 hdl badI hfixed hpeq hchgLo hloss hsc0x1 hsf hcr0x0 hDeq hg1c3x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf51 hep0 hzd hg1c3x0 hdl badI hfixed hpe0x0 hpeq hchgLo hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c3x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf52 hep0 hzd hg1c3x0 hdl badI hfixed hcf hch hpeq hmp hpar1x0 hloss hsc1x1 hmcap hsf hpb0x1 hwr hcr0x0 hDeq hg1c3x2
            · exact transportLeaf53 hep0 hh hzd hg1c3x0 hdl hpb1x1 badI hfixed hcf hch hpeq hmp hpar1x0 hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c3x2
            · exact transportLeaf54 hep0 hh hpb2x0 hzd hg1c3x0 hdl hpb2x1 badI hfixed hcf hch hpeq hmp hpar1x0 hloss hsc1x1 hsf hwr hcr0x0 hDeq hg1c3x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf55 hep0 hP hm ho hg1c3x0 hdl badI hfixed hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c3x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf56 hep0 hh ho hyd hg1c3x0 hdl badI hfixed hff hpe0x1 hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c3x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf57 hep0 hh ho hyd hg1c3x0 hdl badI hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c3x2
            · exact transportLeaf58 hep0 hh ho hyd hg1c3x0 hdl hpb1x1 badI hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c3x2
            · exact transportLeaf59 hep0 hh ho hyd hg1c3x0 hdl hpb2x1 badI hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c3x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf55 hep0 hP hm ho hg1c3x0 hdl badI hfixed hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c3x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf60 hep0 hg ho hzd hg1c3x0 hdl badI hfixed hpe0x0 hpeq hcr2x1 hchgLo hloss hsc1x1 hsf hwr hDeq hg1c3x2
          · exact transportLeaf61 hep0 hh ho hyd hzd hg1c3x0 hdl badI hfixed hff hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c3x2

private theorem lossIFixed10R25_high_int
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
    (hres : 0 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) (rho dn blocks : ℤ) (hfixed : H = 1024) (haz : az = 64 * rho) (hden : zd = 1024 * dn) (hch : chg = 2048 * blocks) (hpar : g1 = chg ∨ g1 = chg + H) :
    24 * (g1 - R) ≤ 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) := by
  by_contra! bad
  have badI : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hpar with hpar0x0 | hpar1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf62 hres hg hg1_0 ho hzd badI ha hpeq hpar0x0 hloss hsc0x1 hsf hSeq hcr0x0 hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf1 hep0 hg hg1_0 ho hzd hdl badI hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hwr hcr0x0 hDeq hg1c0x1
          · exact transportLeaf63 hep0 hg1_0 hzd hdl badI ha hpeq hpar0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf3 hep0 hg1_0 hm ho hwp hdl badI hpeq hpar0x0 hloss hsc0x1 hsf hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf64 hep0 hg1_0 ho hyd hdl badI ha hpe0x1 hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hcr1x0 hDeq hg1c0x1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf65 hep0 ho hwp hdl badI hcf ha hpeq hmp hg1c0x0 hpar0x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hDeq hg1c0x1
            · exact transportLeaf66 hep0 hh ho hwp hdl hpb1x1 badI hcf ha hpeq hmp hg1c0x0 hpar0x0 hloss hmcap hsf hpe1x0 hwr hDeq hg1c0x1
            · exact transportLeaf67 hep0 hP hh ho hpb2x0 hdl hpb2x1 badI hcf ha hpeq hmp hg1c0x0 hpar0x0 hloss hsf hpe1x0 hwr hDeq hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf68 hep0 hg hg1_0 hm ho hzd hdl badI hpeq hcr2x1 hpar0x0 hloss hsc0x1 hsf hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf69 hep0 hg1_0 hzd hdl badI hpe0x0 hpeq hcr2x1 hpar0x0 hloss hsc1x1 hmcap hsf hwr hDeq hg1c0x1
          · exact transportLeaf70 hep0 hg1_0 hzd hdl badI ha hpeq hcr2x1 hpar0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hg1c0x1
    · exact transportLeaf71 hchg hfixed hg1c0x0 hpar1x0
  · rcases hpar with hpar0x0 | hpar1x0
    · exact transportLeaf23 hfixed hch hg1c1x0 hpar0x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf72 hep0 hm hzd hdl hsc0x0 badI hpeq hg1c1x0 hpar1x0 hloss hsc0x1 hsf hwr hcr0x0 hDeq hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf73 hep0 hzd hdl badI hpe0x0 hpeq hchgLo hg1c1x0 hloss hsc1x1 hsf hwr hsc1x0 hcr0x0 hDeq hg1c1x2
          · exact transportLeaf74 hep0 hzd hdl badI hratio hfixed hVeq ha haz hpeq hg1c1x0 hpar1x0 hdeq hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf75 hep0 hm ho hyd hdl badI hfixed hpeq hchgLo hg1c1x0 hloss hsc0x1 hsf hcr1x0 hDeq hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf76 hep0 hh ho hyd hdl badI hfixed hff hpe0x1 hpe0x0 hpeq hchgLo hg1c1x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c1x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf77 hep0 hh ho hyd hdl badI hfixed hcf hff hpeq hmp hchgLo hg1c1x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
            · exact transportLeaf78 hep0 hh ho hyd hdl hpb1x1 badI hfixed hcf hff hpeq hmp hchgLo hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
            · exact transportLeaf79 hep0 hh ho hyd hdl hpb2x1 badI hfixed hcf hff hpeq hmp hchgLo hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf80 hres ho hyd badI hfixed ha hpeq hcr2x0 hcr2x1 hchgLo hg1c1x0 hloss hsc0x1 hsf hSeq hDeq hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf81 hep0 ho hyd hzd hdl badI hfixed hpe0x0 hpeq hcr2x0 hcr2x1 hchgLo hg1c1x0 hloss hsc1x1 hsf hwr hDeq hg1c1x2
          · exact transportLeaf82 hep0 hh ho hyd hzd hdl badI hfixed hff hpeq hcr2x0 hcr2x1 hchgLo hg1c1x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c1x2
  · rcases hpar with hpar0x0 | hpar1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf83 hP hres hh ho hg1c2x0 badI hfixed hcf hff hpeq hpar0x0 hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf84 hep0 hzd hg1c2x0 hdl badI hfixed hpe0x0 hpeq hpar0x0 hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c2x2
          · exact transportLeaf85 hres hzd hg1c2x0 badI hfixed ha hpeq hpar0x0 hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf86 hep0 hm ho hyd hg1c2x0 hdl badI hfixed hpeq hpar0x0 hloss hsc0x1 hsf hcr1x0 hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf87 hep0 hh ho hyd hg1c2x0 hdl badI hfixed hff hpe0x1 hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf88 hep0 hg hm ho hyd hg1c2x0 hdl badI hfixed hcf hpeq hmp hpar0x0 hloss hsf hpb0x1 hcr1x0 hDeq hg1c2x2
            · exact transportLeaf89 hep0 hh ho hyd hg1c2x0 hdl hpb1x1 badI hfixed hcf hff hpeq hmp hpar0x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf90 hep0 hh hm ho hyd hg1c2x0 hdl hpb2x1 badI hfixed hcf hpeq hmp hpar0x0 hloss hsf hwr hcr1x0 hDeq hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf91 hres hg hh ho hzd hg1c2x0 badI hfixed hff hpeq hcr2x1 hpar0x0 hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf92 hep0 hh ho hwp hg1c2x0 hdl badI hfixed hff hpe0x1 hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hDeq hyy1 hg1c2x2
          · exact transportLeaf93 hres hzd hg1c2x0 badI hfixed ha hpeq hcr2x1 hpar0x0 hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hDeq hg1c2x2
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf94 hep0 hP hm ho hg1c2x0 hdl badI hfixed hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf95 hep0 hP ho hzd hg1c2x0 hdl badI hfixed hcf hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hwr hcr0x0 hDeq hg1c2x2
          · exact transportLeaf96 hep0 hzd hg1c2x0 hdl badI hfixed ha hch hpeq hchgLo hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf94 hep0 hP hm ho hg1c2x0 hdl badI hfixed hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf97 hep0 hh ho hyd hg1c2x0 hdl badI hfixed hff hpe0x1 hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf98 hep0 hh ho hyd hg1c2x0 hdl badI hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf99 hep0 hh ho hyd hg1c2x0 hdl hpb1x1 badI hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf100 hep0 hh ho hyd hg1c2x0 hdl hpb2x1 badI hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf94 hep0 hP hm ho hg1c2x0 hdl badI hfixed hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf101 hep0 hg ho hzd hg1c2x0 hdl badI hfixed hpe0x0 hpeq hcr2x1 hchgLo hloss hsc1x1 hsf hwr hDeq hg1c2x2
          · exact transportLeaf102 hep0 ho hyd hzd hg1c2x0 hdl badI hfixed ha hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hpe1x0 hwr hDeq hg1c2x2

private theorem lossIFixed10R25_exception_int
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
    (hres : 0 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) (rho dn blocks : ℤ) (hfixed : H = 1024) (haz : az = 64 * rho) (hden : zd = 1024 * dn) (hch : chg = 2048 * blocks) (hpar : g1 = chg ∨ g1 = chg + H) :
    24 * (g1 - R) ≤ 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) := by
  by_contra! bad
  have badI : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (0) + 1 ≤ 24 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hpar with hpar0x0 | hpar1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf0 hep0 hg hg1_0 hm ho hzd hdl badI hpeq hpar0x0 hloss hsc0x1 hsf hcr0x0 hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf1 hep0 hg hg1_0 ho hzd hdl badI hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hwr hcr0x0 hDeq hg1c0x1
          · exact transportLeaf2 hep0 hg hh hzd hdl badI hff hpeq hg1c0x0 hpar0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf3 hep0 hg1_0 hm ho hwp hdl badI hpeq hpar0x0 hloss hsc0x1 hsf hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf103 hep0 hh ho hyd hdl badI hff hpe0x1 hpe0x0 hpeq hg1c0x0 hpar0x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c0x1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf5 hep0 hg ho hwp hdl badI hcf hpeq hmp hg1c0x0 hpar0x0 hloss hsc1x1 hsf hpb0x1 hwr hDeq hg1c0x1
            · exact transportLeaf6 hep0 hh ho hpb1x0 hwp hdl hpb1x1 badI hcf hpeq hmp hg1c0x0 hpar0x0 hloss hsc1x1 hsf hwr hDeq hg1c0x1
            · exact transportLeaf104 hep0 hh hpb2x0 hyd ha hdl hpb2x1 badI hcf hff hpeq hmp hg1c0x0 hpar0x0 hloss hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf8 hep0 hP hg1_0 hm ho hdl badI hcf hpeq hpar0x0 hloss hsc0x1 hsf hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf9 hep0 hP hg1_0 ho hzd hdl badI hcf hpe0x0 hpeq hcr2x1 hpar0x0 hloss hsc1x1 hsf hwr hDeq hg1c0x1
          · exact transportLeaf105 hep0 hg hh hzd hdl badI hff hpeq hcr2x1 hg1c0x0 hpar0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
    · exact transportLeaf71 hchg hfixed hg1c0x0 hpar1x0
  · rcases hpar with hpar0x0 | hpar1x0
    · exact transportLeaf23 hfixed hch hg1c1x0 hpar0x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf106 hep0 hm hzd hdl hsc0x0 badI hpeq hchgLo hg1c1x0 hloss hsc0x1 hsf hwr hcr0x0 hDeq hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf73 hep0 hzd hdl badI hpe0x0 hpeq hchgLo hg1c1x0 hloss hsc1x1 hsf hwr hsc1x0 hcr0x0 hDeq hg1c1x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf107 hep0 ha hdl badI hratio hfixed hcf hVeq haz hpeq hmp hchgLo hg1c1x0 hdeq hloss hsc1x1 hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x1 hg1c1x2
            · exact transportLeaf108 hep0 hres hh ha hpb1x1 badI hratio hfixed hcf hVeq haz hpeq hmp hchgLo hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x1 hg1c1x2
            · exact transportLeaf109 hep0 hh hpb2x0 hzd ha hdl hpb2x1 badI hratio hfixed hcf hVeq haz hpeq hmp hchgLo hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf75 hep0 hm ho hyd hdl badI hfixed hpeq hchgLo hg1c1x0 hloss hsc0x1 hsf hcr1x0 hDeq hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf76 hep0 hh ho hyd hdl badI hfixed hff hpe0x1 hpe0x0 hpeq hchgLo hg1c1x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c1x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf110 hep0 ho hyd hdl badI hfixed hcf hpeq hmp hchgLo hg1c1x0 hloss hsc1x1 hmcap hsf hpb0x1 hwr hcr1x0 hDeq hg1c1x2
            · exact transportLeaf111 hep0 hh ho hyd hdl hpb1x1 badI hfixed hcf hpeq hmp hchgLo hg1c1x0 hloss hsc1x1 hmcap hsf hwr hcr1x0 hDeq hg1c1x2
            · exact transportLeaf112 hep0 hh ho hyd hdl hpb2x1 badI hfixed hcf hpeq hmp hchgLo hg1c1x0 hloss hsc1x1 hmcap hsf hwr hcr1x0 hDeq hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf113 hep0 hh hm hyd ha hdl badI hfixed hff hpeq hcr2x0 hcr2x1 hchgLo hg1c1x0 hloss hsc0x1 hsf hDeq hyy1 hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf114 hep0 hh hyd hzd ha hdl badI hfixed hff hpe0x0 hpeq hcr2x0 hcr2x1 hchgLo hg1c1x0 hloss hsc1x1 hsf hwr hDeq hyy1 hg1c1x2
          · exact transportLeaf115 hep0 hh hyd hzd ha hdl badI hfixed hff hpeq hcr2x0 hcr2x1 hchgLo hg1c1x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c1x2
  · rcases hpar with hpar0x0 | hpar1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf116 hep0 hg hm ho hzd hg1c2x0 hdl badI hfixed hpeq hpar0x0 hloss hsc0x1 hsf hcr0x0 hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf117 hep0 hg hh hzd ha hg1c2x0 hdl badI hfixed hff hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hwr hcr0x0 hDeq hyy1 hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf118 hep0 hzd hg1c2x0 hdl badI hfixed hcf hpeq hmp hpar0x0 hloss hsc1x1 hmcap hsf hpb0x1 hwr hcr0x0 hDeq hg1c2x2
            · exact transportLeaf119 hep0 hh hzd hg1c2x0 hdl hpb1x1 badI hfixed hcf hpeq hmp hpar0x0 hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c2x2
            · exact transportLeaf120 hep0 hh hzd hg1c2x0 hdl hpb2x1 badI hfixed hcf hpeq hmp hpar0x0 hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf86 hep0 hm ho hyd hg1c2x0 hdl badI hfixed hpeq hpar0x0 hloss hsc0x1 hsf hcr1x0 hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf87 hep0 hh ho hyd hg1c2x0 hdl badI hfixed hff hpe0x1 hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf121 hep0 hh ho hyd hg1c2x0 hdl badI hfixed hcf hff hpeq hmp hpar0x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf89 hep0 hh ho hyd hg1c2x0 hdl hpb1x1 badI hfixed hcf hff hpeq hmp hpar0x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf90 hep0 hh hm ho hyd hg1c2x0 hdl hpb2x1 badI hfixed hcf hpeq hmp hpar0x0 hloss hsf hwr hcr1x0 hDeq hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf122 hep0 hg hm ho hzd hg1c2x0 hdl badI hfixed hpeq hcr2x1 hpar0x0 hloss hsc0x1 hsf hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf123 hep0 hg ho hzd hg1c2x0 hdl badI hfixed hpe0x0 hpeq hcr2x1 hpar0x0 hloss hsc1x1 hsf hwr hDeq hg1c2x2
          · exact transportLeaf124 hep0 hh hyd hzd hg1c2x0 hdl badI hfixed hff hpeq hcr2x0 hcr2x1 hpar0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c2x2
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf125 hep0 hg hm ho hzd hg1c2x0 hdl badI hfixed hpeq hchgLo hloss hsc0x1 hsf hcr0x0 hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf126 hep0 hzd hg1c2x0 hdl badI hfixed hpe0x0 hpeq hchgLo hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf127 hep0 ha hg1c2x0 hdl badI hfixed hcf hch hpeq hmp hpar1x0 hloss hsc1x1 hsf hpb0x1 hpe1x0 hwr hcr0x0 hDeq hg1c2x1 hg1c2x2
            · exact transportLeaf128 hep0 hh ha hg1c2x0 hdl hpb1x1 badI hfixed hcf hch hpeq hmp hpar1x0 hloss hsc1x1 hsf hpe1x0 hwr hcr0x0 hDeq hg1c2x1 hg1c2x2
            · exact transportLeaf129 hep0 hh hpb2x0 hzd hg1c2x0 hdl hpb2x1 badI hfixed hcf hch hpeq hmp hpar1x0 hloss hsc1x1 hsf hwr hcr0x0 hDeq hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf94 hep0 hP hm ho hg1c2x0 hdl badI hfixed hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf97 hep0 hh ho hyd hg1c2x0 hdl badI hfixed hff hpe0x1 hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf98 hep0 hh ho hyd hg1c2x0 hdl badI hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf99 hep0 hh ho hyd hg1c2x0 hdl hpb1x1 badI hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf100 hep0 hh ho hyd hg1c2x0 hdl hpb2x1 badI hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf94 hep0 hP hm ho hg1c2x0 hdl badI hfixed hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf130 hep0 hP ho hzd hg1c2x0 hdl badI hfixed hcf hpe0x0 hpeq hcr2x1 hchgLo hloss hsc1x1 hsf hwr hDeq hg1c2x2
          · exact transportLeaf131 hep0 hh ho hyd hzd hg1c2x0 hdl badI hfixed hff hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c2x2

private theorem lossIFixed10R25_three_int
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
    (hres : 18 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) (rho dn blocks : ℤ) (hfixed : H = 1024) (haz : az = 64 * rho) (hden : zd = 1024 * dn) (hch : chg = 2048 * blocks) (hpar : g1 = chg ∨ g1 = chg + H) :
    24 * (g1 - R) ≤ 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) := by
  by_contra! bad
  have badI : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (-121) + 1 ≤ 24 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hpar with hpar0x0 | hpar1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf132 hg1_0 hm hzd hres badI hratio hVeq ha hpeq hpar0x0 hdeq hloss hsc0x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf133 hep0 hzd hres badI ha hpe0x1 hpeq hg1c0x0 hpar0x0 hloss hmcap hsf hSeq hwr hsc1x0 hcr0x0 hDeq hg1c0x1
          · exact transportLeaf134 hg1_0 hzd hres badI ha hpeq hpar0x0 hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf135 hyd hres hh badI hratio hVeq hff ha hpeq hg1c0x0 hpar0x0 hdeq hloss hsc0x1 hsf hSeq hcr1x0 hDeq hyy1 hden hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf136 hep0 hyd hres hh badI hff ha hpe0x1 hpeq hg1c0x0 hpar0x0 hloss hmcap hsf hSeq hsc1x0 hcr1x0 hDeq hyy1 hg1c0x1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf137 hres badI hcf ha hpeq hmp hg1c0x0 hpar0x0 hloss hmcap hsf hpb0x1 hSeq hpe1x0 hwr hsc1x0 hDeq hg1c0x1
            · exact transportLeaf138 hep0 hwp hdl hpb1x1 hh badI hcf hff ha hpeq hmp hg1c0x0 hpar0x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
            · exact transportLeaf139 hep0 hpb2x0 hyd hdl hpb2x1 hh badI hcf hff ha hpeq hmp hg1c0x0 hpar0x0 hloss hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf140 hm hzd hres badI hratio hVeq ha hpeq hcr2x1 hg1c0x0 hpar0x0 hdeq hloss hsc0x1 hmcap hsf hSeq hwr hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf141 hep0 hzd hres badI ha hpe0x1 hpeq hcr2x1 hg1c0x0 hpar0x0 hloss hmcap hsf hSeq hwr hsc1x0 hDeq hg1c0x1
          · exact transportLeaf142 hm hzd hres badI ha hpeq hcr2x1 hg1c0x0 hpar0x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hg1c0x1
    · exact transportLeaf71 hchg hfixed hg1c0x0 hpar1x0
  · rcases hpar with hpar0x0 | hpar1x0
    · exact transportLeaf23 hfixed hch hg1c1x0 hpar0x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf143 hm hzd hres badI hratio hVeq ha hpeq hg1c1x0 hpar1x0 hdeq hloss hsc0x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf144 hep0 hm hzd hres badI hratio hVeq ha haz hpe0x0 hpeq hg1c1x0 hpar1x0 hdeq hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c1x2
          · exact transportLeaf145 hzd hres badI hratio hfixed hVeq ha haz hpeq hchgLo hg1c1x0 hdeq hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf146 hep0 hm ho hyd hdl badI hfixed hpeq hchgLo hg1c1x0 hloss hsc0x1 hsf hcr1x0 hDeq hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf147 hep0 hchg ho hyd hdl hh badI hfixed hff hpe0x1 hpe0x0 hpeq hg1c1x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c1x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf148 hep0 hchg hyd hdl hh badI hfixed hcf hff ha hpeq hmp hg1c1x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
            · exact transportLeaf149 hep0 hchg ho hyd hdl hpb1x1 hh badI hfixed hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
            · exact transportLeaf150 hep0 hchg ho hyd hdl hpb2x1 hh badI hfixed hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf151 ho hyd hres hh badI hfixed hff hpeq hcr2x0 hcr2x1 hchgLo hg1c1x0 hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf152 hep0 hyd hzd hres hh badI hfixed hff ha hpe0x0 hpeq hcr2x0 hcr2x1 hchgLo hg1c1x0 hloss hsc1x1 hsf hSeq hwr hDeq hyy1 hg1c1x2
          · exact transportLeaf153 hyd hzd hres hh badI hfixed hff ha hpeq hcr2x0 hcr2x1 hchgLo hg1c1x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c1x2
  · rcases hpar with hpar0x0 | hpar1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf154 hg ho hzd hres hg1c2x0 hh badI hfixed hff hpeq hpar0x0 hloss hsc0x1 hsf hSeq hcr0x0 hDeq hyy1 hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf155 hep0 hP hzd hg1c2x0 hdl hh badI hfixed hcf hff ha hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hwr hcr0x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf156 hep0 hzd hg1c2x0 hdl badI hfixed ha hpeq hpar0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf157 hep0 hm ho hyd hg1c2x0 hdl badI hfixed hpeq hpar0x0 hloss hsc0x1 hsf hcr1x0 hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf158 hep0 ho hyd hg1c2x0 hdl hh badI hfixed hff hpe0x1 hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf159 hep0 ho hyd hg1c2x0 hdl hh badI hfixed hcf hff hpeq hmp hpar0x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf160 hep0 ho hyd hg1c2x0 hdl hpb1x1 hh badI hfixed hcf hff hpeq hmp hpar0x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf161 hep0 hm ho hyd hg1c2x0 hdl hpb2x1 hh badI hfixed hcf hpeq hmp hpar0x0 hloss hsf hwr hcr1x0 hDeq hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf162 hg ho hzd hres hg1c2x0 hh badI hfixed hff hpeq hcr2x1 hpar0x0 hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf163 hep0 hP ho hg1c2x0 hdl hh badI hfixed hcf hff hpe0x1 hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hDeq hyy1 hg1c2x2
          · exact transportLeaf164 hep0 hyd hzd hg1c2x0 hdl hh badI hfixed hff hpeq hcr2x0 hcr2x1 hpar0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c2x2
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf165 hep0 hP hm ho hg1c2x0 hdl badI hfixed hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf166 hep0 hg hzd hres hg1c2x0 hh badI hfixed hff hpe0x0 hpeq hchgLo hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf167 hzd hres hg1c2x0 badI hfixed ha hch hpeq hpar1x0 hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf165 hep0 hP hm ho hg1c2x0 hdl badI hfixed hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf168 hep0 ho hyd hg1c2x0 hdl hh badI hfixed hff hpe0x1 hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf169 hep0 ho hyd hg1c2x0 hdl hh badI hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf170 hep0 ho hyd hg1c2x0 hdl hpb1x1 hh badI hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf171 hep0 ho hyd hg1c2x0 hdl hpb2x1 hh badI hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf165 hep0 hP hm ho hg1c2x0 hdl badI hfixed hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf172 hep0 hP ho hzd hg1c2x0 hdl badI hfixed hcf hpe0x0 hpeq hcr2x1 hchgLo hloss hsc1x1 hsf hwr hDeq hg1c2x2
          · exact transportLeaf173 hep0 hyd hzd hg1c2x0 hdl hh badI hfixed hff ha hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c2x2

private theorem lossIFixed10R25_one_int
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
    (hres : -10 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) (rho dn blocks : ℤ) (hfixed : H = 1024) (haz : az = 64 * rho) (hden : zd = 1024 * dn) (hch : chg = 2048 * blocks) (hpar : g1 = chg ∨ g1 = chg + H) :
    24 * (g1 - R) ≤ 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) := by
  by_contra! bad
  have badI : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hpar with hpar0x0 | hpar1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf174 hh hres hg hg1_0 hm hzd badI hff hpeq hpar0x0 hloss hsc0x1 hmcap hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf175 hep0 hg1_0 hzd hdl badI hpe0x0 hpeq hpar0x0 hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c0x1
          · exact transportLeaf176 hh hres hg hzd badI hff hpeq hg1c0x0 hpar0x0 hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf177 hh hep0 hP ha hm hdl badI hcf hff hpeq hg1c0x0 hpar0x0 hloss hsc0x1 hsf hDeq hyy1 hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf178 hh hep0 hP hm hdl badI hcf hff hpe0x1 hpe0x0 hpeq hg1c0x0 hpar0x0 hloss hsc1x1 hsf hDeq hyy1 hg1c0x1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf179 hep0 ha hm hdl badI hcf hpeq hmp hg1c0x0 hpar0x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hDeq hg1c0x1
            · exact transportLeaf180 hh hep0 hP hm hpb1x0 hdl hpb1x1 badI hcf hff hpeq hmp hg1c0x0 hpar0x0 hloss hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
            · exact transportLeaf181 hh hep0 hP hpb2x0 hyd hdl hpb2x1 badI hcf hff hpeq hmp hg1c0x0 hpar0x0 hloss hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf182 hh hres hP hg1_0 hm hzd badI hcf hff hpeq hcr2x1 hpar0x0 hloss hsc0x1 hmcap hsf hSeq hwr hDeq hyy1 hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf183 hep0 hg1_0 hzd hdl badI hpe0x0 hpeq hcr2x1 hpar0x0 hloss hsc1x1 hmcap hsf hwr hDeq hg1c0x1
          · exact transportLeaf184 hh hep0 hg hzd hdl badI hff hpeq hcr2x1 hg1c0x0 hpar0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
    · exact transportLeaf71 hchg hfixed hg1c0x0 hpar1x0
  · rcases hpar with hpar0x0 | hpar1x0
    · exact transportLeaf23 hfixed hch hg1c1x0 hpar0x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf185 hh hep0 hP ha hm hdl badI hcf hff hpeq hg1c1x0 hpar1x0 hloss hsc0x1 hsf hDeq hyy1 hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf186 hep0 hzd hdl badI hpe0x0 hpeq hg1c1x0 hpar1x0 hloss hsc1x1 hsf hwr hsc1x0 hcr0x0 hDeq hg1c1x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf187 hres ha hzd badI hratio hfixed hcf hVeq haz hpeq hmp hchgLo hg1c1x0 hdeq hloss hsc1x1 hmcap hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
            · exact transportLeaf188 hh hres hep0 ha hpb1x0 hzd hpb1x1 badI hratio hfixed hcf hVeq haz hpeq hmp hchgLo hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
            · exact transportLeaf189 hh hres hep0 ha hpb2x0 hzd hpb2x1 badI hratio hfixed hcf hVeq haz hpeq hmp hchgLo hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf190 hh hres ha hyd badI hfixed hff hpeq hchgLo hg1c1x0 hloss hsc0x1 hsf hSeq hcr1x0 hDeq hyy1 hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf191 hh ho hep0 hyd hdl badI hfixed hff hpe0x1 hpe0x0 hpeq hchgLo hg1c1x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c1x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf192 hh ho hep0 hyd hdl badI hfixed hcf hff hpeq hmp hchgLo hg1c1x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
            · exact transportLeaf193 hh ho hep0 hyd hdl hpb1x1 badI hfixed hcf hff hpeq hmp hchgLo hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
            · exact transportLeaf194 hh ho hep0 hyd hdl hpb2x1 badI hfixed hcf hff hpeq hmp hchgLo hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf195 ho hep0 hm hyd hdl badI hfixed hpeq hcr2x0 hcr2x1 hchgLo hg1c1x0 hloss hsc0x1 hsf hDeq hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf196 hh hres hep0 ha hyd hzd badI hfixed hff hpe0x0 hpeq hcr2x0 hcr2x1 hchgLo hg1c1x0 hloss hsc1x1 hsf hSeq hwr hDeq hyy1 hg1c1x2
          · exact transportLeaf197 hh ho hep0 hyd hzd hdl badI hfixed hff hpeq hcr2x0 hcr2x1 hchgLo hg1c1x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c1x2
  · rcases hpar with hpar0x0 | hpar1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf198 ho hep0 hg hm hzd hg1c2x0 hdl badI hfixed hpeq hpar0x0 hloss hsc0x1 hsf hcr0x0 hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf199 hh hres hep0 ha hg hzd hg1c2x0 badI hfixed hff hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf200 hep0 hzd hg1c2x0 hdl badI hfixed hcf hpeq hmp hpar0x0 hloss hsc1x1 hmcap hsf hpb0x1 hwr hcr0x0 hDeq hg1c2x2
            · exact transportLeaf201 hh hep0 hzd hg1c2x0 hdl hpb1x1 badI hfixed hcf hpeq hmp hpar0x0 hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c2x2
            · exact transportLeaf202 hh hep0 hzd hg1c2x0 hdl hpb2x1 badI hfixed hcf hpeq hmp hpar0x0 hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf203 hh hep0 ha hm hyd hg1c2x0 hdl badI hfixed hff hpeq hpar0x0 hloss hsc0x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf204 hh ho hep0 hyd hg1c2x0 hdl badI hfixed hff hpe0x1 hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf205 hh ho hep0 hyd hg1c2x0 hdl badI hfixed hcf hff hpeq hmp hpar0x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf206 hh hep0 ha hyd hg1c2x0 hdl hpb1x1 badI hfixed hcf hff hpeq hmp hpar0x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf207 hh ho hep0 hm hyd hg1c2x0 hdl hpb2x1 badI hfixed hcf hpeq hmp hpar0x0 hloss hsf hwr hcr1x0 hDeq hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf208 hh ho hres hg hzd hg1c2x0 badI hfixed hff hpeq hcr2x1 hpar0x0 hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf209 hh hep0 hP ha hg1c2x0 hdl badI hfixed hcf hff hpe0x1 hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hDeq hyy1 hg1c2x2
          · exact transportLeaf210 hh hep0 hyd hzd hg1c2x0 hdl badI hfixed hff hpeq hcr2x0 hcr2x1 hpar0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c2x2
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf211 hh hep0 hP ha hm hg1c2x0 hdl badI hfixed hcf hff hpeq hchgLo hloss hsc0x1 hsf hDeq hyy1 hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf212 hep0 hzd hg1c2x0 hdl badI hfixed hpe0x0 hpeq hchgLo hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf213 hres hzd hg1c2x0 badI hfixed hcf hch hpeq hmp hpar1x0 hloss hsc1x1 hmcap hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
            · exact transportLeaf214 hh hep0 hzd hg1c2x0 hdl hpb1x1 badI hfixed hcf hch hpeq hmp hpar1x0 hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c2x2
            · exact transportLeaf215 hh hep0 hpb2x0 hzd hg1c2x0 hdl hpb2x1 badI hfixed hcf hch hpeq hmp hpar1x0 hloss hsc1x1 hsf hwr hcr0x0 hDeq hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf211 hh hep0 hP ha hm hg1c2x0 hdl badI hfixed hcf hff hpeq hchgLo hloss hsc0x1 hsf hDeq hyy1 hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf216 hh ho hep0 hyd hg1c2x0 hdl badI hfixed hff hpe0x1 hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf217 hh ho hep0 hyd hg1c2x0 hdl badI hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf218 hh ho hep0 hyd hg1c2x0 hdl hpb1x1 badI hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf219 hh ho hep0 hyd hg1c2x0 hdl hpb2x1 badI hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf220 ho hep0 hP hm hg1c2x0 hdl badI hfixed hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf221 hh hep0 hP ha hzd hg1c2x0 hdl badI hfixed hcf hff hpe0x0 hpeq hcr2x1 hchgLo hloss hsc1x1 hsf hwr hDeq hyy1 hg1c2x2
          · exact transportLeaf222 hh hep0 ha hyd hzd hg1c2x0 hdl badI hfixed hff hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c2x2

private theorem lossIFixed10R25_zero_int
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
    (hres : -11 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) (rho dn blocks : ℤ) (hfixed : H = 1024) (haz : az = 64 * rho) (hden : zd = 1024 * dn) (hch : chg = 2048 * blocks) (hpar : g1 = chg ∨ g1 = chg + H) :
    24 * (g1 - R) ≤ 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) := by
  by_contra! bad
  have badI : 3 * k + 85 * x + 7 * zz + 4 * chg + (-4) * (loss - k) + (46) + 1 ≤ 24 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hpar with hpar0x0 | hpar1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf223 hep0 hg1_0 hm hzd hdl badI hpeq hpar0x0 hloss hsc0x1 hmcap hsf hwr hcr0x0 hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf175 hep0 hg1_0 hzd hdl badI hpe0x0 hpeq hpar0x0 hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c0x1
          · exact transportLeaf224 hh hep0 hg hm hzd hdl badI hff hpeq hg1c0x0 hpar0x0 hloss hmcap hsf hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf225 hh hep0 hP ha hg1_0 hm hdl badI hcf hff hpeq hpar0x0 hloss hsc0x1 hsf hDeq hyy1 hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf226 hh hep0 hP ha hdl badI hcf hff hpe0x1 hpe0x0 hpeq hg1c0x0 hpar0x0 hloss hsc1x1 hsf hDeq hyy1 hg1c0x1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf227 ho hep0 hm hyd hdl badI hcf hpeq hmp hg1c0x0 hpar0x0 hloss hmcap hsf hpb0x1 hwr hcr1x0 hDeq hg1c0x1
            · exact transportLeaf228 hh ho hep0 hP hm hdl hpb1x1 badI hcf hpeq hmp hg1c0x0 hpar0x0 hloss hsf hwr hDeq hg1c0x1
            · exact transportLeaf229 hh ho hep0 hm hwp hdl hpb2x1 badI hcf hpeq hmp hg1c0x0 hpar0x0 hloss hsf hwr hDeq hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf230 hep0 hg1_0 hm hzd hdl badI hpeq hcr2x1 hpar0x0 hloss hsc0x1 hmcap hsf hwr hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf183 hep0 hg1_0 hzd hdl badI hpe0x0 hpeq hcr2x1 hpar0x0 hloss hsc1x1 hmcap hsf hwr hDeq hg1c0x1
          · exact transportLeaf231 hh hep0 hg hm hzd hdl badI hff hpeq hcr2x1 hg1c0x0 hpar0x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
    · exact transportLeaf71 hchg hfixed hg1c0x0 hpar1x0
  · rcases hpar with hpar0x0 | hpar1x0
    · exact transportLeaf23 hfixed hch hg1c1x0 hpar0x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf232 hh hep0 hP ha hm hdl badI hcf hff hpeq hchgLo hg1c1x0 hloss hsc0x1 hsf hDeq hyy1 hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf233 hep0 hzd hdl badI hpe0x0 hpeq hchgLo hg1c1x0 hloss hsc1x1 hsf hwr hsc1x0 hcr0x0 hDeq hg1c1x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf234 hres hep0 ha hdl badI hratio hfixed hcf hVeq haz hpeq hmp hg1c1x0 hpar1x0 hdeq hloss hsc1x1 hmcap hsf hpb0x1 hSeq hpe1x0 hwr hDeq hg1c1x1 hg1c1x2
            · exact transportLeaf235 hh hres hep0 ha hpb1x0 hzd hpb1x1 badI hratio hfixed hcf hVeq haz hpeq hmp hchgLo hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
            · exact transportLeaf236 hh hres hep0 ha hpb2x0 hzd hpb2x1 badI hratio hfixed hcf hVeq haz hpeq hmp hchgLo hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf237 ho hep0 hm hyd hdl badI hfixed hpeq hchgLo hg1c1x0 hloss hsc0x1 hsf hcr1x0 hDeq hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf191 hh ho hep0 hyd hdl badI hfixed hff hpe0x1 hpe0x0 hpeq hchgLo hg1c1x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c1x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf192 hh ho hep0 hyd hdl badI hfixed hcf hff hpeq hmp hchgLo hg1c1x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
            · exact transportLeaf193 hh ho hep0 hyd hdl hpb1x1 badI hfixed hcf hff hpeq hmp hchgLo hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
            · exact transportLeaf194 hh ho hep0 hyd hdl hpb2x1 badI hfixed hcf hff hpeq hmp hchgLo hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf195 ho hep0 hm hyd hdl badI hfixed hpeq hcr2x0 hcr2x1 hchgLo hg1c1x0 hloss hsc0x1 hsf hDeq hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf238 hh hep0 ha hyd hzd hdl badI hfixed hff hpe0x0 hpeq hcr2x0 hcr2x1 hchgLo hg1c1x0 hloss hsc1x1 hsf hwr hDeq hyy1 hg1c1x2
          · exact transportLeaf197 hh ho hep0 hyd hzd hdl badI hfixed hff hpeq hcr2x0 hcr2x1 hchgLo hg1c1x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c1x2
  · rcases hpar with hpar0x0 | hpar1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf239 hh hep0 hP ha hm hg1c2x0 hdl badI hfixed hcf hff hpeq hpar0x0 hloss hsc0x1 hsf hDeq hyy1 hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf240 hh hep0 hg hzd hg1c2x0 hdl badI hfixed hff hpe0x1 hpeq hpar0x0 hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hyy1 hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf200 hep0 hzd hg1c2x0 hdl badI hfixed hcf hpeq hmp hpar0x0 hloss hsc1x1 hmcap hsf hpb0x1 hwr hcr0x0 hDeq hg1c2x2
            · exact transportLeaf201 hh hep0 hzd hg1c2x0 hdl hpb1x1 badI hfixed hcf hpeq hmp hpar0x0 hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c2x2
            · exact transportLeaf202 hh hep0 hzd hg1c2x0 hdl hpb2x1 badI hfixed hcf hpeq hmp hpar0x0 hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf241 ho hep0 hm hyd hg1c2x0 hdl badI hfixed hpeq hpar0x0 hloss hsc0x1 hsf hcr1x0 hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf204 hh ho hep0 hyd hg1c2x0 hdl badI hfixed hff hpe0x1 hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf205 hh ho hep0 hyd hg1c2x0 hdl badI hfixed hcf hff hpeq hmp hpar0x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf206 hh hep0 ha hyd hg1c2x0 hdl hpb1x1 badI hfixed hcf hff hpeq hmp hpar0x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf207 hh ho hep0 hm hyd hg1c2x0 hdl hpb2x1 badI hfixed hcf hpeq hmp hpar0x0 hloss hsf hwr hcr1x0 hDeq hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf242 hh hep0 ha hg hm hzd hg1c2x0 hdl badI hfixed hff hpeq hcr2x1 hpar0x0 hloss hsc0x1 hsf hDeq hyy1 hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf209 hh hep0 hP ha hg1c2x0 hdl badI hfixed hcf hff hpe0x1 hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hDeq hyy1 hg1c2x2
          · exact transportLeaf210 hh hep0 hyd hzd hg1c2x0 hdl badI hfixed hff hpeq hcr2x0 hcr2x1 hpar0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c2x2
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf211 hh hep0 hP ha hm hg1c2x0 hdl badI hfixed hcf hff hpeq hchgLo hloss hsc0x1 hsf hDeq hyy1 hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf212 hep0 hzd hg1c2x0 hdl badI hfixed hpe0x0 hpeq hchgLo hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf243 hep0 ha hg1c2x0 hdl badI hfixed hcf hch hpeq hmp hpar1x0 hloss hsc1x1 hsf hpb0x1 hpe1x0 hwr hcr0x0 hDeq hg1c2x1 hg1c2x2
            · exact transportLeaf244 hh hep0 ha hg1c2x0 hdl hpb1x1 badI hfixed hcf hch hpeq hmp hpar1x0 hloss hsc1x1 hsf hpe1x0 hwr hcr0x0 hDeq hg1c2x1 hg1c2x2
            · exact transportLeaf245 hh hep0 ha hg1c2x0 hdl hpb2x1 badI hfixed hcf hch hpeq hmp hpar1x0 hloss hsc1x1 hsf hpe1x0 hwr hcr0x0 hDeq hg1c2x1 hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf211 hh hep0 hP ha hm hg1c2x0 hdl badI hfixed hcf hff hpeq hchgLo hloss hsc0x1 hsf hDeq hyy1 hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf216 hh ho hep0 hyd hg1c2x0 hdl badI hfixed hff hpe0x1 hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf217 hh ho hep0 hyd hg1c2x0 hdl badI hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf218 hh ho hep0 hyd hg1c2x0 hdl hpb1x1 badI hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf219 hh ho hep0 hyd hg1c2x0 hdl hpb2x1 badI hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf220 ho hep0 hP hm hg1c2x0 hdl badI hfixed hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf246 ho hep0 hP hzd hg1c2x0 hdl badI hfixed hcf hpe0x0 hpeq hcr2x1 hchgLo hloss hsc1x1 hsf hwr hDeq hg1c2x2
          · exact transportLeaf247 hh ho hep0 hyd hzd hg1c2x0 hdl badI hfixed hff hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c2x2

theorem TerminalPointRows.loss_I_Fixed10R25 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (az orderH charge : ℤ) (hH : 16 ≤ orderH)
    (ratioOrder : 4 * az = n.secondDenominator + 4 * n.terminalDenominator +
      3 * n.terminalVOrder - n.resultantDirection - n.finalSource)
    (chargeNonnegative : 0 ≤ charge) (chargeLower : n.secondNumerator - orderH ≤ charge)
    (g1ZeroOrH : n.secondNumerator ≤ 0 ∨ orderH ≤ n.secondNumerator)
    (g1HOr2H : n.secondNumerator ≤ orderH ∨ 2 * orderH ≤ n.secondNumerator)
    (ratioGap : 16 * az ≤ 5 * orderH ∨ 6 * orderH ≤ 16 * az)
    (rho dn blocks : ℤ) (hfix : orderH=1024) (azFix : az=64*rho) (dFix : n.secondDenominator=1024*dn) (cFix : charge=2048*blocks) (par : n.secondNumerator=charge ∨ n.secondNumerator=charge+orderH) :
    24 * (n.secondNumerator - n.firstDirection) ≤ 3 * n.determinant + 85 * n.terminalDenominator + 7 * n.finalSource + 4 * charge + (-4) * n.signedCost + k.lossIBonusFixed10R25 := by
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusFixed10R25, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossIFixed10R25_exterior_int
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
       charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_ext rfl) ratioGap rho dn blocks hfix azFix dFix cFix par
    unfold TerminalPointNumbers.signedCost
    linarith only [hgoal]
  | high =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusFixed10R25, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossIFixed10R25_high_int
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
      (by have := data.high_resultant rfl (Or.inl rfl); omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap rho dn blocks hfix azFix dFix cFix par
    unfold TerminalPointNumbers.signedCost
    linarith only [hgoal]
  | exception =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusFixed10R25, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossIFixed10R25_exception_int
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
      (by have := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap rho dn blocks hfix azFix dFix cFix par
    unfold TerminalPointNumbers.signedCost
    linarith only [hgoal]
  | three =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusFixed10R25, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossIFixed10R25_three_int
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
      (by have := data.three_resultant rfl; omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap rho dn blocks hfix azFix dFix cFix par
    unfold TerminalPointNumbers.signedCost
    linarith only [hgoal]
  | one =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusFixed10R25, mul_one] at hsc hpe hpb ⊢
    have hgoal := lossIFixed10R25_one_int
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
      (by have := data.one_resultant rfl; omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap rho dn blocks hfix azFix dFix cFix par
    unfold TerminalPointNumbers.signedCost
    linarith only [hgoal]
  | zero =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusFixed10R25, mul_one] at hsc hpe hpb ⊢
    have hgoal := lossIFixed10R25_zero_int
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
      (by have := data.zero_resultant rfl; omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap rho dn blocks hfix azFix dFix cFix par
    unfold TerminalPointNumbers.signedCost
    linarith only [hgoal]

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
