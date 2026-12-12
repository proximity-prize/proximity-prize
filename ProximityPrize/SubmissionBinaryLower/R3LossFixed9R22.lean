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
def TerminalSiteKind.lossIBonusFixed9R22 : TerminalSiteKind → ℤ
  | .three => -74
  | .one => 56
  | .zero => 56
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

private theorem transportLeaf0 {o g g1 zd wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ g1) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ zd) (u6 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u7 : 2 * ep ≤ k) (u8 : fw = wp + (R - g1)) (u9 : g1 = chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf1 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ g1) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : ep ≤ th - m) (u8 : fw = wp + (R - g1)) (u9 : g1 = chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : o = 2 * e2 + zz) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf2 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 0 ≤ zd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g1 = 0) (u9 : g1 = chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  first
  | omega
  | rcases (show x ≤ (0:ℤ) ∨ (1:ℤ) ≤ x by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]

private theorem transportLeaf3 {o g1 wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g1) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ wp) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : fw = wp + (R - g1)) (u8 : g1 = chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : o = 2 * e2 + zz) (u12 : x = e2 + wp) (u13 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf4 {a h o g1 wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g1) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ wp) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf5 {a o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 0 ≤ g1) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : P = e2 + 2 * wp) (u6 : fw = wp + (R - g1)) (u7 : g - R - pb ≤ P) (u8 : g1 = chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : pb = 0) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf6 {h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ th - ep - h) (u4 : 0 ≤ wp) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 0) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 0) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf7 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g1) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ th - ep - h) (u5 : 0 ≤ yd) (u6 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u7 : 2 * ep ≤ k) (u8 : 2 * pb - (th - ep - h) = 1) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = chg) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 0) : False := by
  first
  | omega
  | rcases (show pb ≤ (0:ℤ) ∨ (1:ℤ) ≤ pb by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, split0]

private theorem transportLeaf8 {o g g1 zd wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ g1) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ zd) (u6 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u7 : 2 * ep ≤ k) (u8 : fw = wp + (R - g1)) (u9 : g + zd ≤ wp) (u10 : g1 = chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf9 {a h o g1 P wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ g1) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf10 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g + zd ≤ wp) (u10 : g1 = 0) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  first
  | omega
  | rcases (show a ≤ (0:ℤ) ∨ (1:ℤ) ≤ a by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]
    · rcases (show R ≤ (-1:ℤ) ∨ (0:ℤ) ≤ R by omega) with split1|split1
      · rcases (show e2 ≤ (0:ℤ) ∨ (1:ℤ) ≤ e2 by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2]
      · rcases (show ep ≤ (-1:ℤ) ∨ (0:ℤ) ≤ ep by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2]

private theorem transportLeaf11 {g1 chg H : ℤ} (u0 : 0 ≤ chg) (u1 : H = 512) (u2 : g1 = 0) (u3 : g1 = chg + H) : False := by
  linarith only [u0, u1, u2, u3]

private theorem transportLeaf12 {o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : 2 * m ≤ th) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : Vv = kr - 2 * x) (u8 : fw = wp + (R - g1)) (u9 : g1 = 0) (u10 : g1 = chg) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 0) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  first
  | omega
  | rcases (show zd ≤ (0:ℤ) ∨ (1:ℤ) ≤ zd by omega) with split0|split0
    · rcases (show x ≤ (-1:ℤ) ∨ (0:ℤ) ≤ x by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1]
      · rcases (show R ≤ (-1:ℤ) ∨ (0:ℤ) ≤ R by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2]
        · rcases (show az ≤ (-1:ℤ) ∨ (0:ℤ) ≤ az by omega) with split3|split3
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]

private theorem transportLeaf13 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u3 : 2 * ep ≤ k) (u4 : ep ≤ th - m) (u5 : fw = wp + (R - g1)) (u6 : g1 = 0) (u7 : g1 = chg) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th) (u10 : o = 2 * e2 + zz) (u11 : th = o + 2 * g) (u12 : th ≤ 2 * m) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  first
  | omega
  | rcases (show x ≤ (-1:ℤ) ∨ (0:ℤ) ≤ x by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0]
    · rcases (show zd ≤ (0:ℤ) ∨ (1:ℤ) ≤ zd by omega) with split1|split1
      · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1]

private theorem transportLeaf14 {a h o g g1 zd wp m yy zz e2 th k kr loss R fw x Vv sc ep chg az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ wp) (u3 : 0 ≤ zd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : Vv = kr - 2 * x) (u8 : a + h = 2 * o + yy) (u9 : az = 32 * rho) (u10 : fw = wp + (R - g1)) (u11 : g1 = 0) (u12 : g1 = chg) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th - m - a = 2 * R) (u19 : th = o + 2 * g) (u20 : th ≤ 2 * m) (u21 : wp = g + zd) (u22 : x = e2 + wp) (u23 : yy ≤ 1) (u24 : zz = 1) : False := by
  first
  | omega
  | rcases (show x ≤ (-1:ℤ) ∨ (0:ℤ) ≤ x by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]
    · rcases (show rho ≤ (0:ℤ) ∨ (1:ℤ) ≤ rho by omega) with split1|split1
      · rcases (show Vv ≤ (0:ℤ) ∨ (1:ℤ) ≤ Vv by omega) with split2|split2
        · rcases (show e2 ≤ (0:ℤ) ∨ (1:ℤ) ≤ e2 by omega) with split3|split3
          · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split4|split4
            · rcases (show zd ≤ (0:ℤ) ∨ (1:ℤ) ≤ zd by omega) with split5|split5
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1]

private theorem transportLeaf15 {o g1 zd wp m zz e2 k kr loss R fw x Vv sc ep chg az dn : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g1) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ wp) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u8 : Vv = kr - 2 * x) (u9 : fw = wp + (R - g1)) (u10 : g1 = chg) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 0) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : x = e2 + wp) (u17 : zd = 512 * dn) (u18 : zz = 1) : False := by
  first
  | omega
  | rcases (show wp ≤ (0:ℤ) ∨ (1:ℤ) ≤ wp by omega) with split0|split0
    · rcases (show e2 ≤ (-1:ℤ) ∨ (0:ℤ) ≤ e2 by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1]
      · rcases (show R ≤ (-1:ℤ) ∨ (0:ℤ) ≤ R by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2]
        · rcases (show dn ≤ (1:ℤ) ∨ (2:ℤ) ≤ dn by omega) with split3|split3
          · rcases (show az ≤ (127:ℤ) ∨ (128:ℤ) ≤ az by omega) with split4|split4
            · rcases (show dn ≤ (0:ℤ) ∨ (1:ℤ) ≤ dn by omega) with split5|split5
              · rcases (show fw ≤ (0:ℤ) ∨ (1:ℤ) ≤ fw by omega) with split6|split6
                · rcases (show fw ≤ (-1:ℤ) ∨ (0:ℤ) ≤ fw by omega) with split7|split7
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7]
                  · rcases (show az ≤ (-1:ℤ) ∨ (0:ℤ) ≤ az by omega) with split8|split8
                    · rcases (show dn ≤ (-1:ℤ) ∨ (0:ℤ) ≤ dn by omega) with split9|split9
                      · rcases (show e2 ≤ (0:ℤ) ∨ (1:ℤ) ≤ e2 by omega) with split10|split10
                        · rcases (show Vv ≤ (0:ℤ) ∨ (1:ℤ) ≤ Vv by omega) with split11|split11
                          · rcases (show az ≤ (-129:ℤ) ∨ (-128:ℤ) ≤ az by omega) with split12|split12
                            · rcases (show dn ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ dn by omega) with split13|split13
                              · rcases (show az ≤ (-257:ℤ) ∨ (-256:ℤ) ≤ az by omega) with split14|split14
                                · rcases (show dn ≤ (-3:ℤ) ∨ (-2:ℤ) ≤ dn by omega) with split15|split15
                                  · rcases (show az ≤ (-385:ℤ) ∨ (-384:ℤ) ≤ az by omega) with split16|split16
                                    · rcases (show dn ≤ (-4:ℤ) ∨ (-3:ℤ) ≤ dn by omega) with split17|split17
                                      · rcases (show az ≤ (-513:ℤ) ∨ (-512:ℤ) ≤ az by omega) with split18|split18
                                        · rcases (show dn ≤ (-5:ℤ) ∨ (-4:ℤ) ≤ dn by omega) with split19|split19
                                          · rcases (show az ≤ (-641:ℤ) ∨ (-640:ℤ) ≤ az by omega) with split20|split20
                                            · rcases (show dn ≤ (-6:ℤ) ∨ (-5:ℤ) ≤ dn by omega) with split21|split21
                                              · rcases (show az ≤ (-769:ℤ) ∨ (-768:ℤ) ≤ az by omega) with split22|split22
                                                · rcases (show dn ≤ (-7:ℤ) ∨ (-6:ℤ) ≤ dn by omega) with split23|split23
                                                  · rcases (show az ≤ (-897:ℤ) ∨ (-896:ℤ) ≤ az by omega) with split24|split24
                                                    · rcases (show dn ≤ (-8:ℤ) ∨ (-7:ℤ) ≤ dn by omega) with split25|split25
                                                      · rcases (show az ≤ (-1025:ℤ) ∨ (-1024:ℤ) ≤ az by omega) with split26|split26
                                                        · rcases (show dn ≤ (-9:ℤ) ∨ (-8:ℤ) ≤ dn by omega) with split27|split27
                                                          · rcases (show az ≤ (-1153:ℤ) ∨ (-1152:ℤ) ≤ az by omega) with split28|split28
                                                            · rcases (show dn ≤ (-10:ℤ) ∨ (-9:ℤ) ≤ dn by omega) with split29|split29
                                                              · rcases (show az ≤ (-1281:ℤ) ∨ (-1280:ℤ) ≤ az by omega) with split30|split30
                                                                · rcases (show dn ≤ (-11:ℤ) ∨ (-10:ℤ) ≤ dn by omega) with split31|split31
                                                                  · rcases (show az ≤ (-1409:ℤ) ∨ (-1408:ℤ) ≤ az by omega) with split32|split32
                                                                    · grind
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31]
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29]
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27]
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25]
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23]
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21]
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17]
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5]
            · rcases (show fw ≤ (-1:ℤ) ∨ (0:ℤ) ≤ fw by omega) with split5|split5
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5]
          · rcases (show fw ≤ (0:ℤ) ∨ (1:ℤ) ≤ fw by omega) with split4|split4
            · rcases (show dn ≤ (2:ℤ) ∨ (3:ℤ) ≤ dn by omega) with split5|split5
              · rcases (show az ≤ (255:ℤ) ∨ (256:ℤ) ≤ az by omega) with split6|split6
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6]
                · rcases (show fw ≤ (-1:ℤ) ∨ (0:ℤ) ≤ fw by omega) with split7|split7
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7]
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7]
              · rcases (show az ≤ (383:ℤ) ∨ (384:ℤ) ≤ az by omega) with split6|split6
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6]
                · rcases (show e2 ≤ (0:ℤ) ∨ (1:ℤ) ≤ e2 by omega) with split7|split7
                  · rcases (show fw ≤ (-1:ℤ) ∨ (0:ℤ) ≤ fw by omega) with split8|split8
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                    · rcases (show R ≤ (1:ℤ) ∨ (2:ℤ) ≤ R by omega) with split9|split9
                      · rcases (show az ≤ (639:ℤ) ∨ (640:ℤ) ≤ az by omega) with split10|split10
                        · rcases (show dn ≤ (4:ℤ) ∨ (5:ℤ) ≤ dn by omega) with split11|split11
                          · rcases (show az ≤ (511:ℤ) ∨ (512:ℤ) ≤ az by omega) with split12|split12
                            · rcases (show dn ≤ (3:ℤ) ∨ (4:ℤ) ≤ dn by omega) with split13|split13
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                        · rcases (show dn ≤ (5:ℤ) ∨ (6:ℤ) ≤ dn by omega) with split11|split11
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                          · rcases (show Vv ≤ (0:ℤ) ∨ (1:ℤ) ≤ Vv by omega) with split12|split12
                            · rcases (show dn ≤ (6:ℤ) ∨ (7:ℤ) ≤ dn by omega) with split13|split13
                              · rcases (show az ≤ (767:ℤ) ∨ (768:ℤ) ≤ az by omega) with split14|split14
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                              · rcases (show az ≤ (895:ℤ) ∨ (896:ℤ) ≤ az by omega) with split14|split14
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                                · rcases (show dn ≤ (7:ℤ) ∨ (8:ℤ) ≤ dn by omega) with split15|split15
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                                  · rcases (show az ≤ (1023:ℤ) ∨ (1024:ℤ) ≤ az by omega) with split16|split16
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                    · rcases (show dn ≤ (8:ℤ) ∨ (9:ℤ) ≤ dn by omega) with split17|split17
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17]
                                      · rcases (show az ≤ (1151:ℤ) ∨ (1152:ℤ) ≤ az by omega) with split18|split18
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                        · rcases (show dn ≤ (9:ℤ) ∨ (10:ℤ) ≤ dn by omega) with split19|split19
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                          · rcases (show az ≤ (1279:ℤ) ∨ (1280:ℤ) ≤ az by omega) with split20|split20
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                            · rcases (show dn ≤ (10:ℤ) ∨ (11:ℤ) ≤ dn by omega) with split21|split21
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21]
                                              · rcases (show az ≤ (1407:ℤ) ∨ (1408:ℤ) ≤ az by omega) with split22|split22
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                                · rcases (show dn ≤ (11:ℤ) ∨ (12:ℤ) ≤ dn by omega) with split23|split23
                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23]
                                                  · rcases (show az ≤ (1535:ℤ) ∨ (1536:ℤ) ≤ az by omega) with split24|split24
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                    · rcases (show dn ≤ (12:ℤ) ∨ (13:ℤ) ≤ dn by omega) with split25|split25
                                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25]
                                                      · rcases (show az ≤ (1663:ℤ) ∨ (1664:ℤ) ≤ az by omega) with split26|split26
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                        · rcases (show dn ≤ (13:ℤ) ∨ (14:ℤ) ≤ dn by omega) with split27|split27
                                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27]
                                                          · rcases (show az ≤ (1791:ℤ) ∨ (1792:ℤ) ≤ az by omega) with split28|split28
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                            · rcases (show dn ≤ (14:ℤ) ∨ (15:ℤ) ≤ dn by omega) with split29|split29
                                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29]
                                                              · rcases (show az ≤ (1919:ℤ) ∨ (1920:ℤ) ≤ az by omega) with split30|split30
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                                · rcases (show dn ≤ (15:ℤ) ∨ (16:ℤ) ≤ dn by omega) with split31|split31
                                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31]
                                                                  · rcases (show az ≤ (2047:ℤ) ∨ (2048:ℤ) ≤ az by omega) with split32|split32
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                    · grind
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5, split6, split7]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0]

private theorem transportLeaf16 {a h o g g1 yd zd wp m yy zz e2 th k kr loss R fw x Vv sc ep chg az dn : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : Vv = kr - 2 * x) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = 0) (u13 : g1 = chg) (u14 : k = 2 * kr) (u15 : loss = -(o + 2 * fw)) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th = o + 2 * g) (u19 : th ≤ 2 * m) (u20 : wp = g1 + yd) (u21 : x = e2 + wp) (u22 : yy ≤ 1) (u23 : zd = 512 * dn) (u24 : zz = 1) : False := by
  first
  | omega
  | rcases (show wp ≤ (0:ℤ) ∨ (1:ℤ) ≤ wp by omega) with split0|split0
    · rcases (show e2 ≤ (-1:ℤ) ∨ (0:ℤ) ≤ e2 by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1]
      · rcases (show R ≤ (-1:ℤ) ∨ (0:ℤ) ≤ R by omega) with split2|split2
        · rcases (show dn ≤ (1:ℤ) ∨ (2:ℤ) ≤ dn by omega) with split3|split3
          · rcases (show m ≤ (1:ℤ) ∨ (2:ℤ) ≤ m by omega) with split4|split4
            · rcases (show Vv ≤ (3:ℤ) ∨ (4:ℤ) ≤ Vv by omega) with split5|split5
              · rcases (show g ≤ (0:ℤ) ∨ (1:ℤ) ≤ g by omega) with split6|split6
                · rcases (show kr ≤ (3:ℤ) ∨ (4:ℤ) ≤ kr by omega) with split7|split7
                  · rcases (show az ≤ (128:ℤ) ∨ (129:ℤ) ≤ az by omega) with split8|split8
                    · rcases (show dn ≤ (0:ℤ) ∨ (1:ℤ) ≤ dn by omega) with split9|split9
                      · rcases (show az ≤ (0:ℤ) ∨ (1:ℤ) ≤ az by omega) with split10|split10
                        · rcases (show sc ≤ (4:ℤ) ∨ (5:ℤ) ≤ sc by omega) with split11|split11
                          · rcases (show g ≤ (-1:ℤ) ∨ (0:ℤ) ≤ g by omega) with split12|split12
                            · rcases (show e2 ≤ (0:ℤ) ∨ (1:ℤ) ≤ e2 by omega) with split13|split13
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                              · rcases (show h ≤ (1:ℤ) ∨ (2:ℤ) ≤ h by omega) with split14|split14
                                · rcases (show loss ≤ (2:ℤ) ∨ (3:ℤ) ≤ loss by omega) with split15|split15
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                                  · rcases (show g ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ g by omega) with split16|split16
                                    · rcases (show dn ≤ (-1:ℤ) ∨ (0:ℤ) ≤ dn by omega) with split17|split17
                                      · rcases (show yy ≤ (0:ℤ) ∨ (1:ℤ) ≤ yy by omega) with split18|split18
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                        · rcases (show h ≤ (0:ℤ) ∨ (1:ℤ) ≤ h by omega) with split19|split19
                                          · rcases (show kr ≤ (0:ℤ) ∨ (1:ℤ) ≤ kr by omega) with split20|split20
                                            · rcases (show e2 ≤ (1:ℤ) ∨ (2:ℤ) ≤ e2 by omega) with split21|split21
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21]
                                              · rcases (show g ≤ (-3:ℤ) ∨ (-2:ℤ) ≤ g by omega) with split22|split22
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17]
                                    · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split17|split17
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17]
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17]
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                            · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split13|split13
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                              · rcases (show e2 ≤ (0:ℤ) ∨ (1:ℤ) ≤ e2 by omega) with split14|split14
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                      · rcases (show kr ≤ (0:ℤ) ∨ (1:ℤ) ≤ kr by omega) with split10|split10
                        · rcases (show g ≤ (-1:ℤ) ∨ (0:ℤ) ≤ g by omega) with split11|split11
                          · rcases (show e2 ≤ (0:ℤ) ∨ (1:ℤ) ≤ e2 by omega) with split12|split12
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                            · rcases (show g ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ g by omega) with split13|split13
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7]
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5]
            · rcases (show Vv ≤ (2:ℤ) ∨ (3:ℤ) ≤ Vv by omega) with split5|split5
              · rcases (show az ≤ (128:ℤ) ∨ (129:ℤ) ≤ az by omega) with split6|split6
                · rcases (show dn ≤ (0:ℤ) ∨ (1:ℤ) ≤ dn by omega) with split7|split7
                  · rcases (show az ≤ (0:ℤ) ∨ (1:ℤ) ≤ az by omega) with split8|split8
                    · rcases (show dn ≤ (-1:ℤ) ∨ (0:ℤ) ≤ dn by omega) with split9|split9
                      · rcases (show e2 ≤ (0:ℤ) ∨ (1:ℤ) ≤ e2 by omega) with split10|split10
                        · rcases (show g ≤ (1:ℤ) ∨ (2:ℤ) ≤ g by omega) with split11|split11
                          · rcases (show az ≤ (-128:ℤ) ∨ (-127:ℤ) ≤ az by omega) with split12|split12
                            · rcases (show dn ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ dn by omega) with split13|split13
                              · rcases (show az ≤ (-256:ℤ) ∨ (-255:ℤ) ≤ az by omega) with split14|split14
                                · rcases (show dn ≤ (-3:ℤ) ∨ (-2:ℤ) ≤ dn by omega) with split15|split15
                                  · rcases (show az ≤ (-384:ℤ) ∨ (-383:ℤ) ≤ az by omega) with split16|split16
                                    · rcases (show dn ≤ (-4:ℤ) ∨ (-3:ℤ) ≤ dn by omega) with split17|split17
                                      · rcases (show az ≤ (-512:ℤ) ∨ (-511:ℤ) ≤ az by omega) with split18|split18
                                        · rcases (show dn ≤ (-5:ℤ) ∨ (-4:ℤ) ≤ dn by omega) with split19|split19
                                          · rcases (show az ≤ (-640:ℤ) ∨ (-639:ℤ) ≤ az by omega) with split20|split20
                                            · rcases (show dn ≤ (-6:ℤ) ∨ (-5:ℤ) ≤ dn by omega) with split21|split21
                                              · rcases (show az ≤ (-768:ℤ) ∨ (-767:ℤ) ≤ az by omega) with split22|split22
                                                · rcases (show dn ≤ (-7:ℤ) ∨ (-6:ℤ) ≤ dn by omega) with split23|split23
                                                  · rcases (show az ≤ (-896:ℤ) ∨ (-895:ℤ) ≤ az by omega) with split24|split24
                                                    · rcases (show dn ≤ (-8:ℤ) ∨ (-7:ℤ) ≤ dn by omega) with split25|split25
                                                      · rcases (show az ≤ (-1024:ℤ) ∨ (-1023:ℤ) ≤ az by omega) with split26|split26
                                                        · rcases (show dn ≤ (-9:ℤ) ∨ (-8:ℤ) ≤ dn by omega) with split27|split27
                                                          · rcases (show az ≤ (-1152:ℤ) ∨ (-1151:ℤ) ≤ az by omega) with split28|split28
                                                            · rcases (show dn ≤ (-10:ℤ) ∨ (-9:ℤ) ≤ dn by omega) with split29|split29
                                                              · rcases (show az ≤ (-1280:ℤ) ∨ (-1279:ℤ) ≤ az by omega) with split30|split30
                                                                · rcases (show dn ≤ (-11:ℤ) ∨ (-10:ℤ) ≤ dn by omega) with split31|split31
                                                                  · rcases (show az ≤ (-1408:ℤ) ∨ (-1407:ℤ) ≤ az by omega) with split32|split32
                                                                    · grind
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31]
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29]
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27]
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25]
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23]
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21]
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17]
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7]
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5]
          · rcases (show g ≤ (1:ℤ) ∨ (2:ℤ) ≤ g by omega) with split4|split4
            · rcases (show dn ≤ (2:ℤ) ∨ (3:ℤ) ≤ dn by omega) with split5|split5
              · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split6|split6
                · rcases (show g ≤ (-1:ℤ) ∨ (0:ℤ) ≤ g by omega) with split7|split7
                  · rcases (show e2 ≤ (0:ℤ) ∨ (1:ℤ) ≤ e2 by omega) with split8|split8
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                    · rcases (show sc ≤ (0:ℤ) ∨ (1:ℤ) ≤ sc by omega) with split9|split9
                      · rcases (show Vv ≤ (-1:ℤ) ∨ (0:ℤ) ≤ Vv by omega) with split10|split10
                        · rcases (show g ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ g by omega) with split11|split11
                          · rcases (show az ≤ (256:ℤ) ∨ (257:ℤ) ≤ az by omega) with split12|split12
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7]
                · rcases (show az ≤ (256:ℤ) ∨ (257:ℤ) ≤ az by omega) with split7|split7
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7]
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7]
              · rcases (show Vv ≤ (2:ℤ) ∨ (3:ℤ) ≤ Vv by omega) with split6|split6
                · rcases (show dn ≤ (3:ℤ) ∨ (4:ℤ) ≤ dn by omega) with split7|split7
                  · rcases (show az ≤ (384:ℤ) ∨ (385:ℤ) ≤ az by omega) with split8|split8
                    · rcases (show kr ≤ (0:ℤ) ∨ (1:ℤ) ≤ kr by omega) with split9|split9
                      · rcases (show g ≤ (-1:ℤ) ∨ (0:ℤ) ≤ g by omega) with split10|split10
                        · rcases (show e2 ≤ (0:ℤ) ∨ (1:ℤ) ≤ e2 by omega) with split11|split11
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                          · rcases (show g ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ g by omega) with split12|split12
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                  · rcases (show kr ≤ (2:ℤ) ∨ (3:ℤ) ≤ kr by omega) with split8|split8
                    · rcases (show dn ≤ (4:ℤ) ∨ (5:ℤ) ≤ dn by omega) with split9|split9
                      · rcases (show az ≤ (512:ℤ) ∨ (513:ℤ) ≤ az by omega) with split10|split10
                        · rcases (show kr ≤ (0:ℤ) ∨ (1:ℤ) ≤ kr by omega) with split11|split11
                          · rcases (show g ≤ (-1:ℤ) ∨ (0:ℤ) ≤ g by omega) with split12|split12
                            · rcases (show e2 ≤ (0:ℤ) ∨ (1:ℤ) ≤ e2 by omega) with split13|split13
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                              · rcases (show g ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ g by omega) with split14|split14
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                      · rcases (show g ≤ (-1:ℤ) ∨ (0:ℤ) ≤ g by omega) with split10|split10
                        · rcases (show e2 ≤ (0:ℤ) ∨ (1:ℤ) ≤ e2 by omega) with split11|split11
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                          · rcases (show sc ≤ (0:ℤ) ∨ (1:ℤ) ≤ sc by omega) with split12|split12
                            · rcases (show Vv ≤ (-1:ℤ) ∨ (0:ℤ) ≤ Vv by omega) with split13|split13
                              · rcases (show sc ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ sc by omega) with split14|split14
                                · rcases (show kr ≤ (1:ℤ) ∨ (2:ℤ) ≤ kr by omega) with split15|split15
                                  · rcases (show Vv ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ Vv by omega) with split16|split16
                                    · rcases (show dn ≤ (8:ℤ) ∨ (9:ℤ) ≤ dn by omega) with split17|split17
                                      · rcases (show g ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ g by omega) with split18|split18
                                        · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split19|split19
                                          · rcases (show kr ≤ (0:ℤ) ∨ (1:ℤ) ≤ kr by omega) with split20|split20
                                            · rcases (show e2 ≤ (1:ℤ) ∨ (2:ℤ) ≤ e2 by omega) with split21|split21
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21]
                                              · rcases (show g ≤ (-3:ℤ) ∨ (-2:ℤ) ≤ g by omega) with split22|split22
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                        · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split19|split19
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                      · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split18|split18
                                        · rcases (show g ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ g by omega) with split19|split19
                                          · rcases (show yy ≤ (0:ℤ) ∨ (1:ℤ) ≤ yy by omega) with split20|split20
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                            · rcases (show h ≤ (0:ℤ) ∨ (1:ℤ) ≤ h by omega) with split21|split21
                                              · rcases (show kr ≤ (0:ℤ) ∨ (1:ℤ) ≤ kr by omega) with split22|split22
                                                · rcases (show e2 ≤ (1:ℤ) ∨ (2:ℤ) ≤ e2 by omega) with split23|split23
                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23]
                                                  · rcases (show g ≤ (-3:ℤ) ∨ (-2:ℤ) ≤ g by omega) with split24|split24
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21]
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                        · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split11|split11
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                          · rcases (show g ≤ (0:ℤ) ∨ (1:ℤ) ≤ g by omega) with split12|split12
                            · rcases (show e2 ≤ (0:ℤ) ∨ (1:ℤ) ≤ e2 by omega) with split13|split13
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                            · rcases (show e2 ≤ (0:ℤ) ∨ (1:ℤ) ≤ e2 by omega) with split13|split13
                              · rcases (show dn ≤ (14:ℤ) ∨ (15:ℤ) ≤ dn by omega) with split14|split14
                                · rcases (show az ≤ (1792:ℤ) ∨ (1793:ℤ) ≤ az by omega) with split15|split15
                                  · rcases (show dn ≤ (13:ℤ) ∨ (14:ℤ) ≤ dn by omega) with split16|split16
                                    · rcases (show az ≤ (1664:ℤ) ∨ (1665:ℤ) ≤ az by omega) with split17|split17
                                      · rcases (show dn ≤ (12:ℤ) ∨ (13:ℤ) ≤ dn by omega) with split18|split18
                                        · rcases (show az ≤ (1536:ℤ) ∨ (1537:ℤ) ≤ az by omega) with split19|split19
                                          · rcases (show dn ≤ (11:ℤ) ∨ (12:ℤ) ≤ dn by omega) with split20|split20
                                            · rcases (show az ≤ (1408:ℤ) ∨ (1409:ℤ) ≤ az by omega) with split21|split21
                                              · rcases (show dn ≤ (10:ℤ) ∨ (11:ℤ) ≤ dn by omega) with split22|split22
                                                · rcases (show az ≤ (1280:ℤ) ∨ (1281:ℤ) ≤ az by omega) with split23|split23
                                                  · rcases (show dn ≤ (9:ℤ) ∨ (10:ℤ) ≤ dn by omega) with split24|split24
                                                    · rcases (show az ≤ (1152:ℤ) ∨ (1153:ℤ) ≤ az by omega) with split25|split25
                                                      · rcases (show dn ≤ (8:ℤ) ∨ (9:ℤ) ≤ dn by omega) with split26|split26
                                                        · rcases (show az ≤ (1024:ℤ) ∨ (1025:ℤ) ≤ az by omega) with split27|split27
                                                          · rcases (show dn ≤ (7:ℤ) ∨ (8:ℤ) ≤ dn by omega) with split28|split28
                                                            · rcases (show az ≤ (896:ℤ) ∨ (897:ℤ) ≤ az by omega) with split29|split29
                                                              · rcases (show dn ≤ (6:ℤ) ∨ (7:ℤ) ≤ dn by omega) with split30|split30
                                                                · rcases (show az ≤ (768:ℤ) ∨ (769:ℤ) ≤ az by omega) with split31|split31
                                                                  · rcases (show dn ≤ (5:ℤ) ∨ (6:ℤ) ≤ dn by omega) with split32|split32
                                                                    · grind
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31]
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29]
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27]
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25]
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23]
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21]
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17]
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                                · rcases (show az ≤ (1920:ℤ) ∨ (1921:ℤ) ≤ az by omega) with split15|split15
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                                  · rcases (show dn ≤ (15:ℤ) ∨ (16:ℤ) ≤ dn by omega) with split16|split16
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                    · rcases (show az ≤ (2048:ℤ) ∨ (2049:ℤ) ≤ az by omega) with split17|split17
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17]
                                      · rcases (show dn ≤ (16:ℤ) ∨ (17:ℤ) ≤ dn by omega) with split18|split18
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                        · rcases (show az ≤ (2176:ℤ) ∨ (2177:ℤ) ≤ az by omega) with split19|split19
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                          · rcases (show dn ≤ (17:ℤ) ∨ (18:ℤ) ≤ dn by omega) with split20|split20
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                            · rcases (show az ≤ (2304:ℤ) ∨ (2305:ℤ) ≤ az by omega) with split21|split21
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21]
                                              · rcases (show dn ≤ (18:ℤ) ∨ (19:ℤ) ≤ dn by omega) with split22|split22
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                                · rcases (show az ≤ (2432:ℤ) ∨ (2433:ℤ) ≤ az by omega) with split23|split23
                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23]
                                                  · rcases (show dn ≤ (19:ℤ) ∨ (20:ℤ) ≤ dn by omega) with split24|split24
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                    · rcases (show az ≤ (2560:ℤ) ∨ (2561:ℤ) ≤ az by omega) with split25|split25
                                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25]
                                                      · rcases (show dn ≤ (20:ℤ) ∨ (21:ℤ) ≤ dn by omega) with split26|split26
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                        · rcases (show az ≤ (2688:ℤ) ∨ (2689:ℤ) ≤ az by omega) with split27|split27
                                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27]
                                                          · rcases (show dn ≤ (21:ℤ) ∨ (22:ℤ) ≤ dn by omega) with split28|split28
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                            · rcases (show az ≤ (2816:ℤ) ∨ (2817:ℤ) ≤ az by omega) with split29|split29
                                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29]
                                                              · rcases (show dn ≤ (22:ℤ) ∨ (23:ℤ) ≤ dn by omega) with split30|split30
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                                · rcases (show az ≤ (2944:ℤ) ∨ (2945:ℤ) ≤ az by omega) with split31|split31
                                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31]
                                                                  · rcases (show dn ≤ (23:ℤ) ∨ (24:ℤ) ≤ dn by omega) with split32|split32
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                    · grind
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                · rcases (show R ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ R by omega) with split7|split7
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7]
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7]
            · rcases (show e2 ≤ (0:ℤ) ∨ (1:ℤ) ≤ e2 by omega) with split5|split5
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5]
        · rcases (show e2 ≤ (0:ℤ) ∨ (1:ℤ) ≤ e2 by omega) with split3|split3
          · rcases (show g ≤ (-1:ℤ) ∨ (0:ℤ) ≤ g by omega) with split4|split4
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4]
            · rcases (show Vv ≤ (0:ℤ) ∨ (1:ℤ) ≤ Vv by omega) with split5|split5
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]

private theorem transportLeaf17 {o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ wp) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : P = e2 + 2 * wp) (u6 : fw = wp + (R - g1)) (u7 : g - R - pb ≤ P) (u8 : g1 = 0) (u9 : g1 = chg) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : pb = 0) (u14 : th = o + 2 * g) (u15 : th ≤ 2 * m) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  first
  | omega
  | rcases (show g ≤ (-1:ℤ) ∨ (0:ℤ) ≤ g by omega) with split0|split0
    · rcases (show e2 ≤ (0:ℤ) ∨ (1:ℤ) ≤ e2 by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0, split1]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0, split1]
    · rcases (show x ≤ (0:ℤ) ∨ (1:ℤ) ≤ x by omega) with split1|split1
      · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split2|split2
        · rcases (show wp ≤ (0:ℤ) ∨ (1:ℤ) ≤ wp by omega) with split3|split3
          · rcases (show R ≤ (0:ℤ) ∨ (1:ℤ) ≤ R by omega) with split4|split4
            · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split5|split5
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0, split1, split2, split3, split4, split5]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0, split1, split2, split3, split4, split5]
            · rcases (show P ≤ (-1:ℤ) ∨ (0:ℤ) ≤ P by omega) with split5|split5
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0, split1, split2, split3, split4, split5]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0, split1, split2, split3, split4, split5]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0, split1, split2, split3]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0, split1, split2]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0, split1]

private theorem transportLeaf18 {a h o g g1 P wp m yy zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ th - ep - h) (u4 : 0 ≤ yy) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 0) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = 0) (u13 : g1 = chg) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : th ≤ 2 * m) (u19 : x = e2 + wp) (u20 : zz = 1) : False := by
  first
  | omega
  | rcases (show e2 ≤ (-1:ℤ) ∨ (0:ℤ) ≤ e2 by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0]
    · rcases (show wp ≤ (0:ℤ) ∨ (1:ℤ) ≤ wp by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1]

private theorem transportLeaf19 {a h o g g1 P wp m yy zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ th - ep - h) (u4 : 0 ≤ yy) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = 0) (u13 : g1 = chg) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : th ≤ 2 * m) (u19 : x = e2 + wp) (u20 : zz = 1) : False := by
  first
  | omega
  | rcases (show pb ≤ (0:ℤ) ∨ (1:ℤ) ≤ pb by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0]
    · rcases (show e2 ≤ (-1:ℤ) ∨ (0:ℤ) ≤ e2 by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1]
      · rcases (show R ≤ (0:ℤ) ∨ (1:ℤ) ≤ R by omega) with split2|split2
        · rcases (show P ≤ (-1:ℤ) ∨ (0:ℤ) ≤ P by omega) with split3|split3
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3]
          · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split4|split4
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4]
            · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split5|split5
              · rcases (show R ≤ (-1:ℤ) ∨ (0:ℤ) ≤ R by omega) with split6|split6
                · rcases (show e2 ≤ (0:ℤ) ∨ (1:ℤ) ≤ e2 by omega) with split7|split7
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7]
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6, split7]
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5, split6]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2, split3, split4, split5]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2]

private theorem transportLeaf20 {o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : 2 * m ≤ th) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : Vv = kr - 2 * x) (u8 : fw = wp + (R - g1)) (u9 : g + zd ≤ wp) (u10 : g1 = 0) (u11 : g1 = chg) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 0) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  first
  | omega
  | rcases (show az ≤ (-1:ℤ) ∨ (0:ℤ) ≤ az by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]
    · rcases (show x ≤ (-1:ℤ) ∨ (0:ℤ) ≤ x by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1]
      · rcases (show R ≤ (-1:ℤ) ∨ (0:ℤ) ≤ R by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2]

private theorem transportLeaf21 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u3 : 2 * ep ≤ k) (u4 : ep ≤ th - m) (u5 : fw = wp + (R - g1)) (u6 : g + zd ≤ wp) (u7 : g1 = 0) (u8 : g1 = chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : o = 2 * e2 + zz) (u12 : th = o + 2 * g) (u13 : th ≤ 2 * m) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  first
  | omega
  | rcases (show x ≤ (-1:ℤ) ∨ (0:ℤ) ≤ x by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0]
    · rcases (show R ≤ (-1:ℤ) ∨ (0:ℤ) ≤ R by omega) with split1|split1
      · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2]
      · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split2|split2
        · rcases (show k ≤ (0:ℤ) ∨ (1:ℤ) ≤ k by omega) with split3|split3
          · rcases (show fw ≤ (0:ℤ) ∨ (1:ℤ) ≤ fw by omega) with split4|split4
            · rcases (show g ≤ (-1:ℤ) ∨ (0:ℤ) ≤ g by omega) with split5|split5
              · rcases (show e2 ≤ (0:ℤ) ∨ (1:ℤ) ≤ e2 by omega) with split6|split6
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6]
                · rcases (show R ≤ (0:ℤ) ∨ (1:ℤ) ≤ R by omega) with split7|split7
                  · rcases (show g ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ g by omega) with split8|split8
                    · rcases (show e2 ≤ (1:ℤ) ∨ (2:ℤ) ≤ e2 by omega) with split9|split9
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                      · rcases (show x ≤ (0:ℤ) ∨ (1:ℤ) ≤ x by omega) with split10|split10
                        · rcases (show g ≤ (-3:ℤ) ∨ (-2:ℤ) ≤ g by omega) with split11|split11
                          · rcases (show e2 ≤ (2:ℤ) ∨ (3:ℤ) ≤ e2 by omega) with split12|split12
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                            · rcases (show g ≤ (-4:ℤ) ∨ (-3:ℤ) ≤ g by omega) with split13|split13
                              · rcases (show e2 ≤ (3:ℤ) ∨ (4:ℤ) ≤ e2 by omega) with split14|split14
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                                · rcases (show g ≤ (-5:ℤ) ∨ (-4:ℤ) ≤ g by omega) with split15|split15
                                  · rcases (show e2 ≤ (4:ℤ) ∨ (5:ℤ) ≤ e2 by omega) with split16|split16
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                    · rcases (show g ≤ (-6:ℤ) ∨ (-5:ℤ) ≤ g by omega) with split17|split17
                                      · rcases (show e2 ≤ (5:ℤ) ∨ (6:ℤ) ≤ e2 by omega) with split18|split18
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                        · rcases (show g ≤ (-7:ℤ) ∨ (-6:ℤ) ≤ g by omega) with split19|split19
                                          · rcases (show e2 ≤ (6:ℤ) ∨ (7:ℤ) ≤ e2 by omega) with split20|split20
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                            · rcases (show g ≤ (-8:ℤ) ∨ (-7:ℤ) ≤ g by omega) with split21|split21
                                              · rcases (show e2 ≤ (7:ℤ) ∨ (8:ℤ) ≤ e2 by omega) with split22|split22
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                                · rcases (show g ≤ (-9:ℤ) ∨ (-8:ℤ) ≤ g by omega) with split23|split23
                                                  · rcases (show e2 ≤ (8:ℤ) ∨ (9:ℤ) ≤ e2 by omega) with split24|split24
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                    · rcases (show g ≤ (-10:ℤ) ∨ (-9:ℤ) ≤ g by omega) with split25|split25
                                                      · rcases (show e2 ≤ (9:ℤ) ∨ (10:ℤ) ≤ e2 by omega) with split26|split26
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                        · rcases (show g ≤ (-11:ℤ) ∨ (-10:ℤ) ≤ g by omega) with split27|split27
                                                          · rcases (show e2 ≤ (10:ℤ) ∨ (11:ℤ) ≤ e2 by omega) with split28|split28
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                            · rcases (show g ≤ (-12:ℤ) ∨ (-11:ℤ) ≤ g by omega) with split29|split29
                                                              · rcases (show e2 ≤ (11:ℤ) ∨ (12:ℤ) ≤ e2 by omega) with split30|split30
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                                · rcases (show g ≤ (-13:ℤ) ∨ (-12:ℤ) ≤ g by omega) with split31|split31
                                                                  · rcases (show e2 ≤ (12:ℤ) ∨ (13:ℤ) ≤ e2 by omega) with split32|split32
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                    · grind
                                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31]
                                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29]
                                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27]
                                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25]
                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23]
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21]
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17]
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5]
            · rcases (show g ≤ (0:ℤ) ∨ (1:ℤ) ≤ g by omega) with split5|split5
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5]
              · rcases (show R ≤ (0:ℤ) ∨ (1:ℤ) ≤ R by omega) with split6|split6
                · rcases (show g ≤ (1:ℤ) ∨ (2:ℤ) ≤ g by omega) with split7|split7
                  · rcases (show fw ≤ (1:ℤ) ∨ (2:ℤ) ≤ fw by omega) with split8|split8
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                  · rcases (show x ≤ (0:ℤ) ∨ (1:ℤ) ≤ x by omega) with split8|split8
                    · rcases (show g ≤ (2:ℤ) ∨ (3:ℤ) ≤ g by omega) with split9|split9
                      · rcases (show fw ≤ (2:ℤ) ∨ (3:ℤ) ≤ fw by omega) with split10|split10
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                      · rcases (show fw ≤ (3:ℤ) ∨ (4:ℤ) ≤ fw by omega) with split10|split10
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                        · rcases (show g ≤ (3:ℤ) ∨ (4:ℤ) ≤ g by omega) with split11|split11
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                          · rcases (show fw ≤ (4:ℤ) ∨ (5:ℤ) ≤ fw by omega) with split12|split12
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                            · rcases (show g ≤ (4:ℤ) ∨ (5:ℤ) ≤ g by omega) with split13|split13
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                              · rcases (show fw ≤ (5:ℤ) ∨ (6:ℤ) ≤ fw by omega) with split14|split14
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                                · rcases (show g ≤ (5:ℤ) ∨ (6:ℤ) ≤ g by omega) with split15|split15
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                                  · rcases (show fw ≤ (6:ℤ) ∨ (7:ℤ) ≤ fw by omega) with split16|split16
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                    · rcases (show g ≤ (6:ℤ) ∨ (7:ℤ) ≤ g by omega) with split17|split17
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17]
                                      · rcases (show fw ≤ (7:ℤ) ∨ (8:ℤ) ≤ fw by omega) with split18|split18
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                        · rcases (show g ≤ (7:ℤ) ∨ (8:ℤ) ≤ g by omega) with split19|split19
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                          · rcases (show fw ≤ (8:ℤ) ∨ (9:ℤ) ≤ fw by omega) with split20|split20
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                            · rcases (show g ≤ (8:ℤ) ∨ (9:ℤ) ≤ g by omega) with split21|split21
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21]
                                              · rcases (show fw ≤ (9:ℤ) ∨ (10:ℤ) ≤ fw by omega) with split22|split22
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                                · rcases (show g ≤ (9:ℤ) ∨ (10:ℤ) ≤ g by omega) with split23|split23
                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23]
                                                  · rcases (show fw ≤ (10:ℤ) ∨ (11:ℤ) ≤ fw by omega) with split24|split24
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                    · rcases (show g ≤ (10:ℤ) ∨ (11:ℤ) ≤ g by omega) with split25|split25
                                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25]
                                                      · rcases (show fw ≤ (11:ℤ) ∨ (12:ℤ) ≤ fw by omega) with split26|split26
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                        · rcases (show g ≤ (11:ℤ) ∨ (12:ℤ) ≤ g by omega) with split27|split27
                                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27]
                                                          · rcases (show fw ≤ (12:ℤ) ∨ (13:ℤ) ≤ fw by omega) with split28|split28
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                            · rcases (show g ≤ (12:ℤ) ∨ (13:ℤ) ≤ g by omega) with split29|split29
                                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29]
                                                              · rcases (show fw ≤ (13:ℤ) ∨ (14:ℤ) ≤ fw by omega) with split30|split30
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                                · rcases (show g ≤ (13:ℤ) ∨ (14:ℤ) ≤ g by omega) with split31|split31
                                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31]
                                                                  · rcases (show fw ≤ (14:ℤ) ∨ (15:ℤ) ≤ fw by omega) with split32|split32
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                    · grind
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3, split4, split5, split6]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2]

private theorem transportLeaf22 {a h o g g1 zd wp m yy zz e2 th k kr loss R fw x Vv sc ep chg az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 0 ≤ zd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : Vv = kr - 2 * x) (u8 : a + h = 2 * o + yy) (u9 : az = 32 * rho) (u10 : fw = wp + (R - g1)) (u11 : g + zd ≤ wp) (u12 : g1 = 0) (u13 : g1 = chg) (u14 : k = 2 * kr) (u15 : loss = -(o + 2 * fw)) (u16 : m ≤ 2 * th) (u17 : o = 2 * e2 + zz) (u18 : sc = k + R - g1) (u19 : th - m - a = 2 * R) (u20 : th = o + 2 * g) (u21 : th ≤ 2 * m) (u22 : x = e2 + wp) (u23 : yy ≤ 1) (u24 : zz = 1) : False := by
  first
  | omega
  | rcases (show x ≤ (-1:ℤ) ∨ (0:ℤ) ≤ x by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]
    · rcases (show rho ≤ (-1:ℤ) ∨ (0:ℤ) ≤ rho by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1]
      · rcases (show wp ≤ (0:ℤ) ∨ (1:ℤ) ≤ wp by omega) with split2|split2
        · rcases (show rho ≤ (0:ℤ) ∨ (1:ℤ) ≤ rho by omega) with split3|split3
          · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split4|split4
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2]

private theorem transportLeaf23 {g1 chg H blocks : ℤ} (u0 : H = 512) (u1 : chg = 1024 * blocks) (u2 : g1 = H) (u3 : g1 = chg) : False := by
  first
  | omega
  | rcases (show blocks ≤ (0:ℤ) ∨ (1:ℤ) ≤ blocks by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, split0]
    · linarith only [u0, u1, u2, u3, split0]

private theorem transportLeaf24 {o g g1 zd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : fw = wp + (R - g1)) (u8 : g1 - H ≤ chg) (u9 : g1 = H) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf25 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : ep ≤ th - m) (u6 : fw = wp + (R - g1)) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th) (u9 : m ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : th = o + 2 * g) (u12 : wp = g + zd) (u13 : x = e2 + wp) (u14 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf26 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u3 : 2 * ep ≤ k) (u4 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u5 : H = 512) (u6 : P = e2 + 2 * wp) (u7 : Vv = kr - 2 * x) (u8 : az = 32 * rho) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 - H ≤ chg) (u12 : g1 = H) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : o = 2 * e2 + zz) (u17 : pb = 0) (u18 : sc = k + R - g1) (u19 : th - m - a = 2 * R) (u20 : th = o + 2 * g) (u21 : wp = g + zd) (u22 : x = e2 + wp) (u23 : zd = 0) (u24 : zz = 0) : False := by
  first
  | omega
  | rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]

private theorem transportLeaf27 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 0 ≤ h) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : Vv = kr - 2 * x) (u10 : az = 32 * rho) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : g1 = H) (u15 : k = 2 * kr) (u16 : loss = -(o + 2 * fw)) (u17 : loss ≤ 2 * m - th) (u18 : o = 2 * e2 + zz) (u19 : sc = k + R - g1) (u20 : th - m - a = 2 * R) (u21 : th = o + 2 * g) (u22 : wp = g + zd) (u23 : x = e2 + wp) (u24 : zd = 0) (u25 : zz = 0) : False := by
  first
  | omega
  | rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0]

private theorem transportLeaf28 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 0 ≤ h) (u3 : 0 ≤ th - ep - h) (u4 : 0 ≤ zd) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u9 : H = 512) (u10 : P = e2 + 2 * wp) (u11 : Vv = kr - 2 * x) (u12 : az = 32 * rho) (u13 : fw = wp + (R - g1)) (u14 : g - R - pb ≤ P) (u15 : g1 - H ≤ chg) (u16 : g1 = H) (u17 : k = 2 * kr) (u18 : loss = -(o + 2 * fw)) (u19 : loss ≤ 2 * m - th) (u20 : o = 2 * e2 + zz) (u21 : sc = k + R - g1) (u22 : th - m - a = 2 * R) (u23 : th = o + 2 * g) (u24 : wp = g + zd) (u25 : x = e2 + wp) (u26 : zz = 0) : False := by
  first
  | omega
  | rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0]

private theorem transportLeaf29 {o g1 P wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : g1 - H ≤ chg) (u9 : g1 = H) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : x = e2 + wp) (u14 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf30 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : H = 512) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 - H ≤ chg) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf31 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : H = 512) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 - H ≤ chg) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf32 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 0) (u8 : H = 512) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf33 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : H = 512) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf34 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : ep ≤ th - m) (u7 : fw = wp + (R - g1)) (u8 : g + zd ≤ wp) (u9 : g1 - H ≤ chg) (u10 : g1 = H) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : th = o + 2 * g) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf35 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : H = 512) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 - H ≤ chg) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf36 {o g g1 zd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * H ≤ g1) (u7 : 2 * ep ≤ k) (u8 : H = 512) (u9 : fw = wp + (R - g1)) (u10 : g1 = chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf37 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : H = 512) (u6 : ep ≤ th - m) (u7 : fw = wp + (R - g1)) (u8 : g1 = chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf38 {o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : H = 512) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : g - R - pb ≤ P) (u9 : g1 = chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf39 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ zd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf40 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ zd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf41 {o g1 yd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : H = 512) (u8 : fw = wp + (R - g1)) (u9 : g1 = chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf42 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : H = 512) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf43 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf44 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 0) (u8 : H = 512) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf45 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : H = 512) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf46 {o g1 P wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g1 = chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf47 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : H = 512) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf48 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * H ≤ g1) (u7 : 2 * ep ≤ k) (u8 : H = 512) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 = chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf49 {o g g1 zd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * H ≤ g1) (u7 : 2 * ep ≤ k) (u8 : H = 512) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf50 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : H = 512) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf51 {a o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H blocks : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : H = 512) (u6 : P = e2 + 2 * wp) (u7 : chg = 1024 * blocks) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 = chg + H) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zd = 0) (u20 : zz = 0) : False := by
  first
  | omega
  | rcases (show blocks ≤ (0:ℤ) ∨ (1:ℤ) ≤ blocks by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0]

private theorem transportLeaf52 {a h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H blocks : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 0 ≤ h) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : chg = 1024 * blocks) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = chg + H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : zd = 0) (u21 : zz = 0) : False := by
  first
  | omega
  | rcases (show blocks ≤ (0:ℤ) ∨ (1:ℤ) ≤ blocks by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, split0]

private theorem transportLeaf53 {a h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H blocks : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 0 ≤ h) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : chg = 1024 * blocks) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = chg + H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : zd = 0) (u21 : zz = 0) : False := by
  first
  | omega
  | rcases (show blocks ≤ (0:ℤ) ∨ (1:ℤ) ≤ blocks by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, split0]
    · rcases (show pb ≤ (0:ℤ) ∨ (1:ℤ) ≤ pb by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, split0, split1]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, split0, split1]

private theorem transportLeaf54 {o g1 yd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : H = 512) (u8 : fw = wp + (R - g1)) (u9 : g1 - H ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf55 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : H = 512) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf56 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf57 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 0) (u8 : H = 512) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf58 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : H = 512) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf59 {o g1 P wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf60 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : H = 512) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 - H ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf61 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * H ≤ g1) (u7 : 2 * ep ≤ k) (u8 : H = 512) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf62 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ g1) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 0 ≤ zd) (u6 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u7 : 2 * ep ≤ k) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf63 {a o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g1) (u2 : 0 ≤ zd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : a = 0) (u6 : fw = wp + (R - g1)) (u7 : g1 = chg) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : th - m - a = 2 * R) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf64 {a o g g1 yd P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g1) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : P = e2 + 2 * wp) (u7 : a = 0) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 = chg) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : wp = g1 + yd) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf65 {a h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : P = e2 + 2 * wp) (u8 : a = 0) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 0) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf66 {a h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : P = e2 + 2 * wp) (u8 : a = 0) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 0) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf67 {o g1 P wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ g1) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g1 = chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : x = e2 + wp) (u14 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf68 {a o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g1) (u2 : 0 ≤ zd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : a = 0) (u6 : fw = wp + (R - g1)) (u7 : g + zd ≤ wp) (u8 : g1 = chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf69 {o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : 2 * m ≤ th) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : Vv = kr - 2 * x) (u8 : fw = wp + (R - g1)) (u9 : g1 = H) (u10 : g1 = chg + H) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 0) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  first
  | omega
  | rcases (show zd ≤ (0:ℤ) ∨ (1:ℤ) ≤ zd by omega) with split0|split0
    · rcases (show x ≤ (-1:ℤ) ∨ (0:ℤ) ≤ x by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1]
      · rcases (show az ≤ (-1:ℤ) ∨ (0:ℤ) ≤ az by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2]
        · rcases (show Vv ≤ (0:ℤ) ∨ (1:ℤ) ≤ Vv by omega) with split3|split3
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3]
          · rcases (show az ≤ (0:ℤ) ∨ (1:ℤ) ≤ az by omega) with split4|split4
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]

private theorem transportLeaf70 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u3 : 2 * ep ≤ k) (u4 : ep ≤ th - m) (u5 : fw = wp + (R - g1)) (u6 : g1 - H ≤ chg) (u7 : g1 = H) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th) (u10 : o = 2 * e2 + zz) (u11 : th = o + 2 * g) (u12 : th ≤ 2 * m) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  first
  | omega
  | rcases (show x ≤ (-1:ℤ) ∨ (0:ℤ) ≤ x by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0]
    · rcases (show zd ≤ (0:ℤ) ∨ (1:ℤ) ≤ zd by omega) with split1|split1
      · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1]

private theorem transportLeaf71 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u3 : 2 * ep ≤ k) (u4 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u5 : H = 512) (u6 : Vv = kr - 2 * x) (u7 : a = 0) (u8 : az = 32 * rho) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : g1 = H) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th - m - a = 2 * R) (u19 : th = o + 2 * g) (u20 : wp = g + zd) (u21 : x = e2 + wp) (u22 : zz = 1) : False := by
  first
  | omega
  | rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
    · rcases (show R ≤ (-154:ℤ) ∨ (-153:ℤ) ≤ R by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0]

private theorem transportLeaf72 {o g1 yd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : H = 512) (u7 : fw = wp + (R - g1)) (u8 : g1 - H ≤ chg) (u9 : g1 = H) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf73 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : H = 512) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 - H ≤ chg) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf74 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : H = 512) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 - H ≤ chg) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf75 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf76 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : H = 512) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf77 {o g g1 yd zd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : H = 512) (u7 : fw = wp + (R - g1)) (u8 : g + zd = g1 + yd) (u9 : g + zd ≤ wp) (u10 : g1 - H ≤ chg) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 0) (u14 : o = 2 * e2 + zz) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf78 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : H = 512) (u7 : ep ≤ th - m) (u8 : fw = wp + (R - g1)) (u9 : g + zd = g1 + yd) (u10 : g + zd ≤ wp) (u11 : g1 - H ≤ chg) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf79 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : H = 512) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 - H ≤ chg) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf80 {o g1 P wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g1 = chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf81 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : H = 512) (u6 : ep ≤ th - m) (u7 : fw = wp + (R - g1)) (u8 : g1 = chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf82 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg H : ℤ} (u0 : 0 ≤ a + zz + 4 * sc) (u1 : 0 ≤ zd) (u2 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u3 : 2 * H ≤ g1) (u4 : H = 512) (u5 : a = 0) (u6 : fw = wp + (R - g1)) (u7 : g1 = chg) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf83 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : H = 512) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf84 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf85 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 0) (u8 : H = 512) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf86 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : H = 512) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf87 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : H = 512) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf88 {a o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : H = 512) (u8 : a = 0) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf89 {o g1 P wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf90 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 - H ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf91 {a o g g1 zd wp m zz e2 th k loss R fw x ep chg H blocks : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : H = 512) (u6 : a = 0) (u7 : chg = 1024 * blocks) (u8 : fw = wp + (R - g1)) (u9 : g1 = chg + H) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  first
  | omega
  | rcases (show blocks ≤ (0:ℤ) ∨ (1:ℤ) ≤ blocks by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0]
    · rcases (show zd ≤ (0:ℤ) ∨ (1:ℤ) ≤ zd by omega) with split1|split1
      · rcases (show x ≤ (511:ℤ) ∨ (512:ℤ) ≤ x by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2]
        · rcases (show R ≤ (-513:ℤ) ∨ (-512:ℤ) ≤ R by omega) with split3|split3
          · rcases (show blocks ≤ (1:ℤ) ∨ (2:ℤ) ≤ blocks by omega) with split4|split4
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4]
          · rcases (show blocks ≤ (1:ℤ) ∨ (2:ℤ) ≤ blocks by omega) with split4|split4
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1]

private theorem transportLeaf92 {o g1 yd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : H = 512) (u8 : fw = wp + (R - g1)) (u9 : g1 - H ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf93 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : H = 512) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf94 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf95 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 0) (u8 : H = 512) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf96 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : H = 512) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf97 {a h o g1 P wp yy zz e2 k loss R fw x sc chg H : ℤ} (u0 : 0 ≤ P) (u1 : 0 ≤ a + zz + 4 * sc) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : H = 512) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf98 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : H = 512) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 - H ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf99 {a o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : H = 512) (u8 : a = 0) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf100 {a o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 1 ≤ a) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : g - R - pb ≤ P) (u9 : g1 = 0) (u10 : g1 = chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf101 {a h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ g1) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 1 ≤ a) (u6 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u7 : 2 * ep ≤ k) (u8 : 2 * pb - (th - ep - h) = 0) (u9 : P = e2 + 2 * wp) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf102 {a h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g1) (u2 : 0 ≤ h) (u3 : 0 ≤ th - ep - h) (u4 : 1 ≤ a) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  first
  | omega
  | rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0]

private theorem transportLeaf103 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 0 ≤ zd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g + zd ≤ wp) (u9 : g1 = 0) (u10 : g1 = chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  first
  | omega
  | rcases (show x ≤ (0:ℤ) ∨ (1:ℤ) ≤ x by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]

private theorem transportLeaf104 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 1 ≤ a) (u2 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u3 : 2 * ep ≤ k) (u4 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u5 : H = 512) (u6 : P = e2 + 2 * wp) (u7 : Vv = kr - 2 * x) (u8 : az = 32 * rho) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 - H ≤ chg) (u12 : g1 = H) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : o = 2 * e2 + zz) (u17 : pb = 0) (u18 : sc = k + R - g1) (u19 : th - m - a = 2 * R) (u20 : th = o + 2 * g) (u21 : wp = g + zd) (u22 : x = e2 + wp) (u23 : zd = 0) (u24 : zz = 1) : False := by
  first
  | omega
  | rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]

private theorem transportLeaf105 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ zd) (u3 : 1 ≤ a) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u8 : H = 512) (u9 : P = e2 + 2 * wp) (u10 : Vv = kr - 2 * x) (u11 : az = 32 * rho) (u12 : fw = wp + (R - g1)) (u13 : g - R - pb ≤ P) (u14 : g1 - H ≤ chg) (u15 : g1 = H) (u16 : k = 2 * kr) (u17 : loss = -(o + 2 * fw)) (u18 : loss ≤ 2 * m - th) (u19 : m ≤ 2 * th) (u20 : o = 2 * e2 + zz) (u21 : sc = k + R - g1) (u22 : th - m - a = 2 * R) (u23 : th = o + 2 * g) (u24 : wp = g + zd) (u25 : x = e2 + wp) (u26 : zz = 1) : False := by
  first
  | omega
  | rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0]

private theorem transportLeaf106 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ th - ep - h) (u3 : 0 ≤ zd) (u4 : 1 ≤ a) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u9 : H = 512) (u10 : P = e2 + 2 * wp) (u11 : Vv = kr - 2 * x) (u12 : az = 32 * rho) (u13 : fw = wp + (R - g1)) (u14 : g - R - pb ≤ P) (u15 : g1 - H ≤ chg) (u16 : g1 = H) (u17 : k = 2 * kr) (u18 : loss = -(o + 2 * fw)) (u19 : loss ≤ 2 * m - th) (u20 : o = 2 * e2 + zz) (u21 : sc = k + R - g1) (u22 : th - m - a = 2 * R) (u23 : th = o + 2 * g) (u24 : wp = g + zd) (u25 : x = e2 + wp) (u26 : zz = 1) : False := by
  first
  | omega
  | rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0]

private theorem transportLeaf107 {a h o g1 yd wp m yy zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ m) (u3 : 0 ≤ yd) (u4 : 1 ≤ a) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : H = 512) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 0) (u14 : o = 2 * e2 + zz) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf108 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf109 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 1 ≤ a) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : H = 512) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 - H ≤ chg) (u14 : g1 = H) (u15 : loss = -(o + 2 * fw)) (u16 : loss ≤ 2 * m - th) (u17 : o = 2 * e2 + zz) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf110 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 1 ≤ a) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : H = 512) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 - H ≤ chg) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf111 {o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : H = 512) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : g - R - pb ≤ P) (u9 : g1 = chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf112 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ zd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf113 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ zd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf114 {a h o g1 yd wp m yy zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ m) (u3 : 0 ≤ yd) (u4 : 1 ≤ a) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * H ≤ g1) (u7 : 2 * ep ≤ k) (u8 : H = 512) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 0) (u14 : o = 2 * e2 + zz) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf115 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * H ≤ g1) (u7 : 2 * ep ≤ k) (u8 : H = 512) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 = chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf116 {a h o g1 P wp m yy zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ h) (u3 : 0 ≤ m) (u4 : 1 ≤ a) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * H ≤ g1) (u7 : 2 * ep ≤ k) (u8 : H = 512) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 0) (u15 : o = 2 * e2 + zz) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf117 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : H = 512) (u6 : ep ≤ th - m) (u7 : fw = wp + (R - g1)) (u8 : g1 - H ≤ chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf118 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az blocks : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 1 ≤ a) (u2 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u6 : H = 512) (u7 : P = e2 + 2 * wp) (u8 : Vv = kr - 2 * x) (u9 : chg = 1024 * blocks) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = chg + H) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : o = 2 * e2 + zz) (u17 : pb = 0) (u18 : sc = k + R - g1) (u19 : th - m - a = 2 * R) (u20 : th = o + 2 * g) (u21 : wp = g + zd) (u22 : x = e2 + wp) (u23 : zd = 0) (u24 : zz = 1) : False := by
  first
  | omega
  | rcases (show blocks ≤ (0:ℤ) ∨ (1:ℤ) ≤ blocks by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]
    · rcases (show Vv ≤ (-1:ℤ) ∨ (0:ℤ) ≤ Vv by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1]
      · rcases (show az ≤ (511:ℤ) ∨ (512:ℤ) ≤ az by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2]
        · rcases (show blocks ≤ (1:ℤ) ∨ (2:ℤ) ≤ blocks by omega) with split3|split3
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3]

private theorem transportLeaf119 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az blocks : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 1 ≤ a) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u8 : H = 512) (u9 : P = e2 + 2 * wp) (u10 : Vv = kr - 2 * x) (u11 : chg = 1024 * blocks) (u12 : fw = wp + (R - g1)) (u13 : g - R - pb ≤ P) (u14 : g1 = chg + H) (u15 : k = 2 * kr) (u16 : loss = -(o + 2 * fw)) (u17 : loss ≤ 2 * m - th) (u18 : o = 2 * e2 + zz) (u19 : sc = k + R - g1) (u20 : th - m - a = 2 * R) (u21 : th = o + 2 * g) (u22 : wp = g + zd) (u23 : x = e2 + wp) (u24 : zd = 0) (u25 : zz = 1) : False := by
  first
  | omega
  | rcases (show blocks ≤ (0:ℤ) ∨ (1:ℤ) ≤ blocks by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0]
    · rcases (show pb ≤ (0:ℤ) ∨ (1:ℤ) ≤ pb by omega) with split1|split1
      · rcases (show Vv ≤ (0:ℤ) ∨ (1:ℤ) ≤ Vv by omega) with split2|split2
        · rcases (show blocks ≤ (1:ℤ) ∨ (2:ℤ) ≤ blocks by omega) with split3|split3
          · rcases (show az ≤ (511:ℤ) ∨ (512:ℤ) ≤ az by omega) with split4|split4
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0, split1, split2, split3, split4]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0, split1, split2, split3, split4]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0, split1, split2, split3]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0, split1, split2]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0, split1]

private theorem transportLeaf120 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az blocks : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 1 ≤ a) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u8 : H = 512) (u9 : P = e2 + 2 * wp) (u10 : Vv = kr - 2 * x) (u11 : chg = 1024 * blocks) (u12 : fw = wp + (R - g1)) (u13 : g - R - pb ≤ P) (u14 : g1 = chg + H) (u15 : k = 2 * kr) (u16 : loss = -(o + 2 * fw)) (u17 : loss ≤ 2 * m - th) (u18 : o = 2 * e2 + zz) (u19 : sc = k + R - g1) (u20 : th - m - a = 2 * R) (u21 : th = o + 2 * g) (u22 : wp = g + zd) (u23 : x = e2 + wp) (u24 : zd = 0) (u25 : zz = 1) : False := by
  first
  | omega
  | rcases (show blocks ≤ (0:ℤ) ∨ (1:ℤ) ≤ blocks by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0]
    · rcases (show Vv ≤ (-1:ℤ) ∨ (0:ℤ) ≤ Vv by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0, split1]
      · rcases (show az ≤ (512:ℤ) ∨ (513:ℤ) ≤ az by omega) with split2|split2
        · rcases (show Vv ≤ (0:ℤ) ∨ (1:ℤ) ≤ Vv by omega) with split3|split3
          · rcases (show az ≤ (511:ℤ) ∨ (512:ℤ) ≤ az by omega) with split4|split4
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0, split1, split2, split3, split4]
            · rcases (show x ≤ (512:ℤ) ∨ (513:ℤ) ≤ x by omega) with split5|split5
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0, split1, split2, split3, split4, split5]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0, split1, split2, split3, split4, split5]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0, split1, split2, split3]
        · rcases (show blocks ≤ (1:ℤ) ∨ (2:ℤ) ≤ blocks by omega) with split3|split3
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0, split1, split2, split3]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0, split1, split2, split3]

private theorem transportLeaf121 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * H ≤ g1) (u7 : 2 * ep ≤ k) (u8 : H = 512) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf122 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ g1) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : a = 1) (u6 : fw = wp + (R - g1)) (u7 : g1 = chg) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 0) (u10 : m + 4 ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf123 {a o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : a = 1) (u6 : ep ≤ a + 2 * R) (u7 : fw = wp + (R - g1)) (u8 : g1 = 0) (u9 : g1 = chg) (u10 : loss = -(o + 2 * fw)) (u11 : m + 4 ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf124 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ g) (u1 : 0 ≤ o) (u2 : 0 ≤ zd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : a = 1) (u6 : fw = wp + (R - g1)) (u7 : g1 = 0) (u8 : g1 = chg) (u9 : loss = -(o + 2 * fw)) (u10 : m + 4 ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf125 {a h o g1 wp yy zz e2 k loss R fw x sc chg : ℤ} (u0 : 0 ≤ g1) (u1 : 0 ≤ wp) (u2 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 2 ≤ h) (u5 : a + h = 2 * o + yy) (u6 : a = 1) (u7 : fw = wp + (R - g1)) (u8 : g1 = chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : x = e2 + wp) (u14 : yy ≤ 1) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf126 {a h o g1 wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ wp) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 2 ≤ h) (u6 : a + h = 2 * o + yy) (u7 : a = 1) (u8 : ep ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g1 = 0) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf127 {a h o g g1 P wp m yy zz e2 th k loss R fw x sc pb chg : ℤ} (u0 : 0 ≤ wp) (u1 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u2 : 18 ≤ a + zz + 4 * sc) (u3 : 2 ≤ h) (u4 : P = e2 + 2 * wp) (u5 : a + h = 2 * o + yy) (u6 : a = 1) (u7 : fw = wp + (R - g1)) (u8 : g - R - pb ≤ P) (u9 : g1 = 0) (u10 : g1 = chg) (u11 : loss = -(o + 2 * fw)) (u12 : m + 4 ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf128 {a h o g g1 P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ wp) (u2 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 2 * pb - (th - ep - h) = 0) (u5 : 2 ≤ h) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : a = 1) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 0) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : m + 4 ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf129 {a h o g g1 P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ wp) (u2 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 2 * pb - (th - ep - h) = 1) (u5 : 2 ≤ h) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : a = 1) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 0) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : m + 4 ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf130 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ g1) (u1 : 0 ≤ m) (u2 : 0 ≤ wp) (u3 : 0 ≤ zd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u5 : 18 ≤ a + zz + 4 * sc) (u6 : 2 ≤ h) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g + zd ≤ wp) (u10 : g1 = chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : m + 4 ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf131 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ g1) (u3 : 0 ≤ zd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u5 : 18 ≤ a + zz + 4 * sc) (u6 : 2 ≤ h) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : m + 4 ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf132 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ wp) (u2 : 0 ≤ zd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : 2 ≤ h) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g + zd ≤ wp) (u9 : g1 = 0) (u10 : g1 = chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : m + 4 ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf133 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg H : ℤ} (u0 : 0 ≤ m) (u1 : 0 ≤ zd) (u2 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : a = 1) (u5 : fw = wp + (R - g1)) (u6 : g1 - H ≤ chg) (u7 : g1 = H) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 0) (u10 : m + 4 ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  first
  | omega
  | rcases (show x ≤ (0:ℤ) ∨ (1:ℤ) ≤ x by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, split0]

private theorem transportLeaf134 {a o g g1 zd wp m zz e2 th k loss R fw x sc ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : a = 1) (u5 : ep ≤ th - m) (u6 : fw = wp + (R - g1)) (u7 : g1 - H ≤ chg) (u8 : g1 = H) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : m + 4 ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf135 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H az rho : ℤ} (u0 : 0 ≤ zd) (u1 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u2 : 18 ≤ a + zz + 4 * sc) (u3 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u4 : H = 512) (u5 : Vv = kr - 2 * x) (u6 : a = 1) (u7 : az = 32 * rho) (u8 : fw = wp + (R - g1)) (u9 : g1 = H) (u10 : g1 = chg + H) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : m + 4 ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g + zd) (u20 : x = e2 + wp) (u21 : zz = 1) : False := by
  first
  | omega
  | rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, split0]

private theorem transportLeaf136 {a h o g1 yd wp m yy zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ yd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : 2 ≤ h) (u6 : H = 512) (u7 : a + h = 2 * o + yy) (u8 : a = 1) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 0) (u14 : o = 2 * e2 + zz) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf137 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : 2 ≤ h) (u6 : H = 512) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 - H ≤ chg) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf138 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : 2 ≤ h) (u6 : H = 512) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 - H ≤ chg) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m + 4 ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf139 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 2 ≤ h) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m + 4 ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf140 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 1) (u6 : 2 ≤ h) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m + 4 ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf141 {a h o g g1 yd zd wp m yy zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ yd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : 2 ≤ h) (u6 : H = 512) (u7 : a + h = 2 * o + yy) (u8 : a = 1) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 - H ≤ chg) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 0) (u16 : o = 2 * e2 + zz) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf142 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ yd) (u2 : 0 ≤ zd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 2 ≤ h) (u6 : H = 512) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 - H ≤ chg) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : m + 4 ≤ 2 * th) (u17 : o = 2 * e2 + zz) (u18 : sc = k + R - g1) (u19 : th = o + 2 * g) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf143 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ yd) (u2 : 0 ≤ zd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : 2 ≤ h) (u6 : H = 512) (u7 : a + h = 2 * o + yy) (u8 : a = 1) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 - H ≤ chg) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m + 4 ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf144 {o g g1 zd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * H ≤ g1) (u7 : 2 * ep ≤ k) (u8 : H = 512) (u9 : fw = wp + (R - g1)) (u10 : g1 = chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf145 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u5 : 18 ≤ a + zz + 4 * sc) (u6 : 2 * H ≤ g1) (u7 : 2 ≤ h) (u8 : H = 512) (u9 : a + h = 2 * o + yy) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf146 {a o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u3 : 2 * H ≤ g1) (u4 : 2 * ep ≤ k) (u5 : H = 512) (u6 : a = 1) (u7 : fw = wp + (R - g1)) (u8 : g1 = chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : m + 4 ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf147 {o g1 yd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : H = 512) (u8 : fw = wp + (R - g1)) (u9 : g1 = chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf148 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 ≤ h) (u7 : H = 512) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf149 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 ≤ h) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : m + 4 ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf150 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : 2 ≤ h) (u8 : H = 512) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = chg) (u14 : loss = -(o + 2 * fw)) (u15 : m + 4 ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf151 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 2 ≤ h) (u8 : H = 512) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = chg) (u14 : loss = -(o + 2 * fw)) (u15 : m + 4 ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf152 {o g1 P wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g1 = chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf153 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u5 : 18 ≤ a + zz + 4 * sc) (u6 : 2 * H ≤ g1) (u7 : 2 ≤ h) (u8 : H = 512) (u9 : a + h = 2 * o + yy) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g + zd ≤ wp) (u13 : g1 = chg) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf154 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ yd) (u2 : 0 ≤ zd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 ≤ h) (u7 : H = 512) (u8 : a + h = 2 * o + yy) (u9 : a = 1) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 = chg) (u14 : loss = -(o + 2 * fw)) (u15 : m + 4 ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf155 {o g1 P wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf156 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ zd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 2 * H ≤ g1) (u6 : 2 ≤ h) (u7 : H = 512) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 - H ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : m + 4 ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf157 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg H blocks : ℤ} (u0 : 0 ≤ zd) (u1 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u2 : 18 ≤ a + zz + 4 * sc) (u3 : 2 * H ≤ g1) (u4 : H = 512) (u5 : a = 1) (u6 : chg = 1024 * blocks) (u7 : fw = wp + (R - g1)) (u8 : g1 = chg + H) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : m + 4 ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  first
  | omega
  | rcases (show blocks ≤ (0:ℤ) ∨ (1:ℤ) ≤ blocks by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0]

private theorem transportLeaf158 {o g1 yd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep ≤ k) (u7 : H = 512) (u8 : fw = wp + (R - g1)) (u9 : g1 - H ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf159 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 ≤ h) (u7 : H = 512) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf160 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 ≤ h) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : m + 4 ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf161 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : 2 ≤ h) (u8 : H = 512) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m + 4 ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf162 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 2 ≤ h) (u8 : H = 512) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m + 4 ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf163 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u5 : 18 ≤ a + zz + 4 * sc) (u6 : 2 * H ≤ g1) (u7 : 2 ≤ h) (u8 : H = 512) (u9 : a + h = 2 * o + yy) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g + zd ≤ wp) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf164 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ yd) (u2 : 0 ≤ zd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * H ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 ≤ h) (u7 : H = 512) (u8 : a + h = 2 * o + yy) (u9 : a = 1) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m + 4 ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf165 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g1) (u2 : 0 ≤ m) (u3 : 0 ≤ zd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : fw = wp + (R - g1)) (u7 : g1 = chg) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf166 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g1) (u2 : 0 ≤ zd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep - 2 ≤ k) (u5 : ep ≤ th - m) (u6 : fw = wp + (R - g1)) (u7 : g1 = chg) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th + 2) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf167 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ g) (u3 : 0 ≤ zd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g1 = 0) (u9 : g1 = chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th + 2) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - 1 - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  first
  | omega
  | rcases (show x ≤ (0:ℤ) ∨ (1:ℤ) ≤ x by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]

private theorem transportLeaf168 {o g1 P wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ m) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : g1 = 0) (u9 : g1 = chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2) (u12 : o = 2 * e2 + zz) (u13 : x = e2 + wp) (u14 : zz = 0) : False := by
  first
  | omega
  | rcases (show wp ≤ (0:ℤ) ∨ (1:ℤ) ≤ wp by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, split0]

private theorem transportLeaf169 {a h o g1 P wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ P) (u4 : 0 ≤ g1) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep - 2 ≤ k) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : ep - 1 ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  first
  | omega
  | rcases (show wp ≤ (0:ℤ) ∨ (1:ℤ) ≤ wp by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0]

private theorem transportLeaf170 {o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ m) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : g - 1 - R - pb ≤ P) (u9 : g1 = 0) (u10 : g1 = chg) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  first
  | omega
  | rcases (show g ≤ (0:ℤ) ∨ (1:ℤ) ≤ g by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0]

private theorem transportLeaf171 {h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ P) (u4 : 0 ≤ m) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep - 2 ≤ k) (u7 : 2 * pb - (th - ep - h - 1) = 0) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 = 0) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  first
  | omega
  | rcases (show wp ≤ (0:ℤ) ∨ (1:ℤ) ≤ wp by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0]

private theorem transportLeaf172 {h o g g1 yd P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ m) (u4 : 0 ≤ yd) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep - 2 ≤ k) (u7 : 2 * pb - (th - ep - h - 1) = 1) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 = 0) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  first
  | omega
  | rcases (show pb ≤ (0:ℤ) ∨ (1:ℤ) ≤ pb by omega) with split0|split0
    · rcases (show P ≤ (-1:ℤ) ∨ (0:ℤ) ≤ P by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1]
      · rcases (show e2 ≤ (-1:ℤ) ∨ (0:ℤ) ≤ e2 by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2]
        · rcases (show g ≤ (-1:ℤ) ∨ (0:ℤ) ≤ g by omega) with split3|split3
          · rcases (show R ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ R by omega) with split4|split4
            · rcases (show x ≤ (0:ℤ) ∨ (1:ℤ) ≤ x by omega) with split5|split5
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4, split5]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3]
    · rcases (show g ≤ (0:ℤ) ∨ (1:ℤ) ≤ g by omega) with split1|split1
      · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2]
      · rcases (show x ≤ (0:ℤ) ∨ (1:ℤ) ≤ x by omega) with split2|split2
        · rcases (show R ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ R by omega) with split3|split3
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3]
          · rcases (show e2 ≤ (-1:ℤ) ∨ (0:ℤ) ≤ e2 by omega) with split4|split4
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2]

private theorem transportLeaf173 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g1) (u2 : 0 ≤ m) (u3 : 0 ≤ zd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : fw = wp + (R - g1)) (u7 : g + zd ≤ wp) (u8 : g1 = chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th = o + 2 * g) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf174 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g1) (u2 : 0 ≤ zd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep - 2 ≤ k) (u5 : ep ≤ th - m) (u6 : fw = wp + (R - g1)) (u7 : g + zd ≤ wp) (u8 : g1 = chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th + 2) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th = o + 2 * g) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf175 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ g) (u3 : 0 ≤ zd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g + zd ≤ wp) (u9 : g1 = 0) (u10 : g1 = chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th + 2) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th - m - 1 - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  first
  | omega
  | rcases (show x ≤ (0:ℤ) ∨ (1:ℤ) ≤ x by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]

private theorem transportLeaf176 {o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep - 2 ≤ k) (u5 : 2 * m ≤ th) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : Vv = kr - 2 * x) (u8 : fw = wp + (R - g1)) (u9 : g1 = H) (u10 : g1 = chg + H) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  first
  | omega
  | rcases (show az ≤ (0:ℤ) ∨ (1:ℤ) ≤ az by omega) with split0|split0
    · rcases (show x ≤ (-1:ℤ) ∨ (0:ℤ) ≤ x by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1]
      · rcases (show zd ≤ (0:ℤ) ∨ (1:ℤ) ≤ zd by omega) with split2|split2
        · rcases (show az ≤ (-1:ℤ) ∨ (0:ℤ) ≤ az by omega) with split3|split3
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3]
          · rcases (show Vv ≤ (-1:ℤ) ∨ (0:ℤ) ≤ Vv by omega) with split4|split4
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]

private theorem transportLeaf177 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u3 : 2 * ep - 2 ≤ k) (u4 : ep ≤ th - m) (u5 : fw = wp + (R - g1)) (u6 : g1 - H ≤ chg) (u7 : g1 = H) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th + 2) (u10 : o = 2 * e2 + zz) (u11 : th = o + 2 * g) (u12 : th ≤ 2 * m) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  first
  | omega
  | rcases (show x ≤ (-1:ℤ) ∨ (0:ℤ) ≤ x by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0]
    · rcases (show zd ≤ (0:ℤ) ∨ (1:ℤ) ≤ zd by omega) with split1|split1
      · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1]

private theorem transportLeaf178 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 0 ≤ zd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep - 2 ≤ k) (u5 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u6 : H = 512) (u7 : P = e2 + 2 * wp) (u8 : Vv = kr - 2 * x) (u9 : az = 32 * rho) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = H) (u13 : g1 = chg + H) (u14 : k = 2 * kr) (u15 : loss = -(o + 2 * fw)) (u16 : loss ≤ 2 * m - th + 2) (u17 : m ≤ 2 * th) (u18 : o = 2 * e2 + zz) (u19 : pb = 0) (u20 : sc = k + R - g1) (u21 : th - m - 1 - a = 2 * R) (u22 : th = o + 2 * g) (u23 : wp = g + zd) (u24 : x = e2 + wp) (u25 : zz = 1) : False := by
  first
  | omega
  | rcases (show rho ≤ (4:ℤ) ∨ (5:ℤ) ≤ rho by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0]
    · rcases (show a ≤ (1:ℤ) ∨ (2:ℤ) ≤ a by omega) with split1|split1
      · rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split2|split2
        · rcases (show x ≤ (178:ℤ) ∨ (179:ℤ) ≤ x by omega) with split3|split3
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0, split1, split2, split3]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0, split1, split2, split3]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0, split1, split2]
      · rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0, split1, split2]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0, split1, split2]

private theorem transportLeaf179 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az rho : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ a) (u4 : 0 ≤ th - ep - h - 1) (u5 : 0 ≤ zd) (u6 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u7 : 2 * pb - (th - ep - h - 1) = 0) (u8 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u9 : H = 512) (u10 : P = e2 + 2 * wp) (u11 : Vv = kr - 2 * x) (u12 : az = 32 * rho) (u13 : fw = wp + (R - g1)) (u14 : g - 1 - R - pb ≤ P) (u15 : g1 = H) (u16 : g1 = chg + H) (u17 : k = 2 * kr) (u18 : loss = -(o + 2 * fw)) (u19 : loss ≤ 2 * m - th + 2) (u20 : o = 2 * e2 + zz) (u21 : sc = k + R - g1) (u22 : th - m - 1 - a = 2 * R) (u23 : th = o + 2 * g) (u24 : wp = g + zd) (u25 : x = e2 + wp) (u26 : zz = 1) : False := by
  first
  | omega
  | rcases (show rho ≤ (4:ℤ) ∨ (5:ℤ) ≤ rho by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0]
    · rcases (show kr ≤ (331:ℤ) ∨ (332:ℤ) ≤ kr by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1]
      · rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split2|split2
        · rcases (show x ≤ (178:ℤ) ∨ (179:ℤ) ≤ x by omega) with split3|split3
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1, split2, split3]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1, split2, split3]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1, split2]

private theorem transportLeaf180 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az rho : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ a) (u4 : 0 ≤ th - ep - h - 1) (u5 : 0 ≤ zd) (u6 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u7 : 2 * pb - (th - ep - h - 1) = 1) (u8 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u9 : H = 512) (u10 : P = e2 + 2 * wp) (u11 : Vv = kr - 2 * x) (u12 : az = 32 * rho) (u13 : fw = wp + (R - g1)) (u14 : g - 1 - R - pb ≤ P) (u15 : g1 = H) (u16 : g1 = chg + H) (u17 : k = 2 * kr) (u18 : loss = -(o + 2 * fw)) (u19 : loss ≤ 2 * m - th + 2) (u20 : o = 2 * e2 + zz) (u21 : sc = k + R - g1) (u22 : th - m - 1 - a = 2 * R) (u23 : th = o + 2 * g) (u24 : wp = g + zd) (u25 : x = e2 + wp) (u26 : zz = 1) : False := by
  first
  | omega
  | rcases (show rho ≤ (4:ℤ) ∨ (5:ℤ) ≤ rho by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0]
    · rcases (show kr ≤ (331:ℤ) ∨ (332:ℤ) ≤ kr by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1]
      · rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split2|split2
        · rcases (show x ≤ (178:ℤ) ∨ (179:ℤ) ≤ x by omega) with split3|split3
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1, split2, split3]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1, split2, split3]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1, split2]

private theorem transportLeaf181 {o g1 yd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ m) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : H = 512) (u7 : fw = wp + (R - g1)) (u8 : g1 - H ≤ chg) (u9 : g1 = H) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2) (u12 : o = 2 * e2 + zz) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf182 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : H = 512) (u7 : a + h = 2 * o + yy) (u8 : ep - 1 ≤ a + 2 * R) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 - H ≤ chg) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf183 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep - 2 ≤ k) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf184 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep - 2 ≤ k) (u7 : 2 * pb - (th - ep - h - 1) = 0) (u8 : H = 512) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - 1 - R - pb ≤ P) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf185 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep - 2 ≤ k) (u7 : 2 * pb - (th - ep - h - 1) = 1) (u8 : H = 512) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - 1 - R - pb ≤ P) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf186 {o g g1 yd zd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ m) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : H = 512) (u7 : fw = wp + (R - g1)) (u8 : g + zd = g1 + yd) (u9 : g + zd ≤ wp) (u10 : g1 - H ≤ chg) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2) (u14 : o = 2 * e2 + zz) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf187 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep - 2 ≤ k) (u7 : H = 512) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 - H ≤ chg) (u14 : g1 = H) (u15 : loss = -(o + 2 * fw)) (u16 : loss ≤ 2 * m - th + 2) (u17 : o = 2 * e2 + zz) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf188 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 0 ≤ zd) (u6 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u7 : 2 * ep - 2 ≤ k) (u8 : H = 512) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf189 {a h o g1 P wp m yy zz e2 k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ m) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * H ≤ g1) (u7 : 2 * ep - 2 ≤ k) (u8 : H = 512) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2) (u15 : o = 2 * e2 + zz) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf190 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ g) (u3 : 0 ≤ zd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : H = 512) (u8 : a + h = 2 * o + yy) (u9 : ep - 1 ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf191 {o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u3 : 2 * H ≤ g1) (u4 : 2 * ep - 2 ≤ k) (u5 : H = 512) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : g - 1 - R - pb ≤ P) (u9 : g1 = chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th + 2) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf192 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ zd) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * H ≤ g1) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 0) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf193 {a h o g g1 P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ a) (u4 : 0 ≤ g) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * H ≤ g1) (u7 : 2 * ep - 2 ≤ k) (u8 : 2 * pb - (th - ep - h - 1) = 1) (u9 : H = 512) (u10 : P = e2 + 2 * wp) (u11 : fw = wp + (R - g1)) (u12 : g - 1 - R - pb ≤ P) (u13 : g1 = chg) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th + 2) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf194 {o g1 yd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ m) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : H = 512) (u8 : fw = wp + (R - g1)) (u9 : g1 = chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2) (u12 : o = 2 * e2 + zz) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf195 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : H = 512) (u8 : a + h = 2 * o + yy) (u9 : ep - 1 ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf196 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf197 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : 2 * pb - (th - ep - h - 1) = 0) (u8 : H = 512) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - 1 - R - pb ≤ P) (u13 : g1 = chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf198 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : 2 * pb - (th - ep - h - 1) = 1) (u8 : H = 512) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - 1 - R - pb ≤ P) (u13 : g1 = chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf199 {o g1 P wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ m) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g1 = chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2) (u13 : o = 2 * e2 + zz) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf200 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ g) (u4 : 0 ≤ zd) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * H ≤ g1) (u7 : 2 * ep - 2 ≤ k) (u8 : H = 512) (u9 : a + h = 2 * o + yy) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g + zd ≤ wp) (u13 : g1 = chg) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th + 2) (u16 : o = 2 * e2 + zz) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf201 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : H = 512) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf202 {a h o g1 P wp m yy zz e2 k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ m) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * H ≤ g1) (u7 : 2 * ep - 2 ≤ k) (u8 : H = 512) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2) (u15 : o = 2 * e2 + zz) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf203 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u3 : 2 * H ≤ g1) (u4 : 2 * ep - 2 ≤ k) (u5 : H = 512) (u6 : ep ≤ th - m) (u7 : fw = wp + (R - g1)) (u8 : g1 - H ≤ chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th + 2) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf204 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc pb chg H az blocks : ℤ} (u0 : -10 ≤ a + zz + 4 * sc) (u1 : 0 ≤ a) (u2 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u3 : 2 * H ≤ g1) (u4 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u5 : H = 512) (u6 : P = e2 + 2 * wp) (u7 : Vv = kr - 2 * x) (u8 : chg = 1024 * blocks) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 = chg + H) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : pb = 0) (u18 : sc = k + R - g1) (u19 : th - m - 1 - a = 2 * R) (u20 : th = o + 2 * g) (u21 : x = e2 + wp) (u22 : zd = 0) (u23 : zz = 1) : False := by
  first
  | omega
  | rcases (show blocks ≤ (0:ℤ) ∨ (1:ℤ) ≤ blocks by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0]
    · rcases (show R ≤ (-511:ℤ) ∨ (-510:ℤ) ≤ R by omega) with split1|split1
      · rcases (show x ≤ (511:ℤ) ∨ (512:ℤ) ≤ x by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2]
        · rcases (show az ≤ (511:ℤ) ∨ (512:ℤ) ≤ az by omega) with split3|split3
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3]
          · rcases (show kr ≤ (1023:ℤ) ∨ (1024:ℤ) ≤ kr by omega) with split4|split4
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3, split4]
            · rcases (show az ≤ (512:ℤ) ∨ (513:ℤ) ≤ az by omega) with split5|split5
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3, split4, split5]
              · rcases (show blocks ≤ (1:ℤ) ∨ (2:ℤ) ≤ blocks by omega) with split6|split6
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3, split4, split5, split6]
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3, split4, split5, split6]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1]

private theorem transportLeaf205 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az blocks : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ a) (u4 : 0 ≤ zd) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * H ≤ g1) (u7 : 2 * pb - (th - ep - h - 1) = 0) (u8 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u9 : H = 512) (u10 : P = e2 + 2 * wp) (u11 : Vv = kr - 2 * x) (u12 : chg = 1024 * blocks) (u13 : fw = wp + (R - g1)) (u14 : g - 1 - R - pb ≤ P) (u15 : g1 = chg + H) (u16 : k = 2 * kr) (u17 : loss = -(o + 2 * fw)) (u18 : loss ≤ 2 * m - th + 2) (u19 : m ≤ 2 * th) (u20 : o = 2 * e2 + zz) (u21 : sc = k + R - g1) (u22 : th - m - 1 - a = 2 * R) (u23 : th = o + 2 * g) (u24 : wp = g + zd) (u25 : x = e2 + wp) (u26 : zz = 1) : False := by
  first
  | omega
  | rcases (show blocks ≤ (0:ℤ) ∨ (1:ℤ) ≤ blocks by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0]
    · rcases (show h ≤ (2:ℤ) ∨ (3:ℤ) ≤ h by omega) with split1|split1
      · rcases (show x ≤ (511:ℤ) ∨ (512:ℤ) ≤ x by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1, split2]
        · rcases (show az ≤ (511:ℤ) ∨ (512:ℤ) ≤ az by omega) with split3|split3
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1, split2, split3]
          · rcases (show pb ≤ (0:ℤ) ∨ (1:ℤ) ≤ pb by omega) with split4|split4
            · rcases (show zd ≤ (0:ℤ) ∨ (1:ℤ) ≤ zd by omega) with split5|split5
              · rcases (show blocks ≤ (1:ℤ) ∨ (2:ℤ) ≤ blocks by omega) with split6|split6
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1, split2, split3, split4, split5, split6]
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1, split2, split3, split4, split5, split6]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1, split2, split3, split4, split5]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1, split2, split3, split4]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1]

private theorem transportLeaf206 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x ep pb chg H blocks : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ th - ep - h - 1) (u3 : 0 ≤ yy) (u4 : 0 ≤ zd) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * H ≤ g1) (u7 : 2 * ep - 2 ≤ k) (u8 : 2 * pb - (th - ep - h - 1) = 1) (u9 : H = 512) (u10 : P = e2 + 2 * wp) (u11 : a + h = 2 * o + yy) (u12 : chg = 1024 * blocks) (u13 : fw = wp + (R - g1)) (u14 : g - 1 - R - pb ≤ P) (u15 : g1 = chg + H) (u16 : loss = -(o + 2 * fw)) (u17 : loss ≤ 2 * m - th + 2) (u18 : o = 2 * e2 + zz) (u19 : th - m - 1 - a = 2 * R) (u20 : th = o + 2 * g) (u21 : wp = g + zd) (u22 : x = e2 + wp) (u23 : yy ≤ 1) (u24 : zz = 1) : False := by
  first
  | omega
  | rcases (show blocks ≤ (0:ℤ) ∨ (1:ℤ) ≤ blocks by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]
    · rcases (show e2 ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ e2 by omega) with split1|split1
      · rcases (show pb ≤ (0:ℤ) ∨ (1:ℤ) ≤ pb by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2]
      · rcases (show x ≤ (511:ℤ) ∨ (512:ℤ) ≤ x by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2]
        · rcases (show blocks ≤ (1:ℤ) ∨ (2:ℤ) ≤ blocks by omega) with split3|split3
          · rcases (show pb ≤ (0:ℤ) ∨ (1:ℤ) ≤ pb by omega) with split4|split4
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4]
            · rcases (show wp ≤ (512:ℤ) ∨ (513:ℤ) ≤ wp by omega) with split5|split5
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3]

private theorem transportLeaf207 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : H = 512) (u8 : a + h = 2 * o + yy) (u9 : ep - 1 ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf208 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf209 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : 2 * pb - (th - ep - h - 1) = 0) (u8 : H = 512) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - 1 - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf210 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : 2 * pb - (th - ep - h - 1) = 1) (u8 : H = 512) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - 1 - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf211 {o g1 P wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ m) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g1 - H ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2) (u13 : o = 2 * e2 + zz) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf212 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ g) (u4 : 0 ≤ zd) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * H ≤ g1) (u7 : 2 * ep - 2 ≤ k) (u8 : H = 512) (u9 : a + h = 2 * o + yy) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g + zd ≤ wp) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th + 2) (u16 : o = 2 * e2 + zz) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf213 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc chg H : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ a) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * H ≤ g1) (u7 : H = 512) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 - H ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf214 {o g1 P wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ g1) (u4 : 0 ≤ m) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep - 2 ≤ k) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g1 = chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2) (u12 : o = 2 * e2 + zz) (u13 : x = e2 + wp) (u14 : zz = 0) : False := by
  first
  | omega
  | rcases (show wp ≤ (0:ℤ) ∨ (1:ℤ) ≤ wp by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, split0]

private theorem transportLeaf215 {a h o g1 P wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ P) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : ep - 1 ≤ a + 2 * R) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  first
  | omega
  | rcases (show wp ≤ (0:ℤ) ∨ (1:ℤ) ≤ wp by omega) with split0|split0
    · rcases (show chg ≤ (-1:ℤ) ∨ (0:ℤ) ≤ chg by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0]

private theorem transportLeaf216 {a o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 0 ≤ m) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep - 2 ≤ k) (u5 : P = e2 + 2 * wp) (u6 : fw = wp + (R - g1)) (u7 : g - 1 - R - pb ≤ P) (u8 : g1 = 0) (u9 : g1 = chg) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : pb = 0) (u14 : th - m - 1 - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  first
  | omega
  | rcases (show R ≤ (-1:ℤ) ∨ (0:ℤ) ≤ R by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0]

private theorem transportLeaf217 {a h o g g1 P wp m yy zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ m) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 0) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 = 0) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  first
  | omega
  | rcases (show wp ≤ (0:ℤ) ∨ (1:ℤ) ≤ wp by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0]

private theorem transportLeaf218 {a h o g g1 P wp m yy zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ wp) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 1) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 = 0) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  first
  | omega
  | rcases (show pb ≤ (0:ℤ) ∨ (1:ℤ) ≤ pb by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0]

private theorem transportLeaf219 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u3 : 2 * ep - 2 ≤ k) (u4 : ep ≤ th - m) (u5 : fw = wp + (R - g1)) (u6 : g1 = H) (u7 : g1 = chg + H) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th + 2) (u10 : o = 2 * e2 + zz) (u11 : th = o + 2 * g) (u12 : th ≤ 2 * m) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  first
  | omega
  | rcases (show x ≤ (-1:ℤ) ∨ (0:ℤ) ≤ x by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0]
    · rcases (show loss ≤ (0:ℤ) ∨ (1:ℤ) ≤ loss by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1]
      · rcases (show zd ≤ (0:ℤ) ∨ (1:ℤ) ≤ zd by omega) with split2|split2
        · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split3|split3
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2, split3]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0, split1, split2]

private theorem transportLeaf220 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u3 : 2 * ep - 2 ≤ k) (u4 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u5 : H = 512) (u6 : P = e2 + 2 * wp) (u7 : Vv = kr - 2 * x) (u8 : az = 32 * rho) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 = H) (u12 : g1 = chg + H) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th + 2) (u16 : o = 2 * e2 + zz) (u17 : pb = 0) (u18 : sc = k + R - g1) (u19 : th - m - 1 - a = 2 * R) (u20 : th = o + 2 * g) (u21 : wp = g + zd) (u22 : x = e2 + wp) (u23 : zd = 0) (u24 : zz = 1) : False := by
  first
  | omega
  | rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
    · rcases (show x ≤ (178:ℤ) ∨ (179:ℤ) ≤ x by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]

private theorem transportLeaf221 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az rho : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep - 2 ≤ k) (u5 : 2 * pb - (th - ep - h - 1) = 0) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : Vv = kr - 2 * x) (u10 : az = 32 * rho) (u11 : fw = wp + (R - g1)) (u12 : g - 1 - R - pb ≤ P) (u13 : g1 - H ≤ chg) (u14 : g1 = H) (u15 : k = 2 * kr) (u16 : loss = -(o + 2 * fw)) (u17 : loss ≤ 2 * m - th + 2) (u18 : o = 2 * e2 + zz) (u19 : sc = k + R - g1) (u20 : th - m - 1 - a = 2 * R) (u21 : th = o + 2 * g) (u22 : wp = g + zd) (u23 : x = e2 + wp) (u24 : zd = 0) (u25 : zz = 1) : False := by
  first
  | omega
  | rcases (show rho ≤ (4:ℤ) ∨ (5:ℤ) ≤ rho by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0]
    · rcases (show kr ≤ (331:ℤ) ∨ (332:ℤ) ≤ kr by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0, split1]
      · rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split2|split2
        · rcases (show x ≤ (178:ℤ) ∨ (179:ℤ) ≤ x by omega) with split3|split3
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0, split1, split2, split3]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0, split1, split2, split3]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0, split1, split2]

private theorem transportLeaf222 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az rho : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ zd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 1) (u7 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u8 : H = 512) (u9 : P = e2 + 2 * wp) (u10 : Vv = kr - 2 * x) (u11 : az = 32 * rho) (u12 : fw = wp + (R - g1)) (u13 : g - 1 - R - pb ≤ P) (u14 : g1 - H ≤ chg) (u15 : g1 = H) (u16 : k = 2 * kr) (u17 : loss = -(o + 2 * fw)) (u18 : loss ≤ 2 * m - th + 2) (u19 : m ≤ 2 * th) (u20 : o = 2 * e2 + zz) (u21 : sc = k + R - g1) (u22 : th - m - 1 - a = 2 * R) (u23 : th = o + 2 * g) (u24 : wp = g + zd) (u25 : x = e2 + wp) (u26 : zz = 1) : False := by
  first
  | omega
  | rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
    · rcases (show x ≤ (178:ℤ) ∨ (179:ℤ) ≤ x by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0]

private theorem transportLeaf223 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep - 2 ≤ k) (u7 : H = 512) (u8 : a + h = 2 * o + yy) (u9 : ep - 1 ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf224 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : H = 512) (u7 : ep ≤ th - m) (u8 : fw = wp + (R - g1)) (u9 : g + zd = g1 + yd) (u10 : g + zd ≤ wp) (u11 : g1 - H ≤ chg) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf225 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 0 ≤ zd) (u6 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u7 : 2 * ep - 2 ≤ k) (u8 : H = 512) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf226 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ yd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : H = 512) (u8 : a + h = 2 * o + yy) (u9 : ep - 1 ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf227 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ g) (u3 : 0 ≤ zd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : H = 512) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf228 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az blocks : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u3 : 2 * H ≤ g1) (u4 : 2 * ep - 2 ≤ k) (u5 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u6 : H = 512) (u7 : P = e2 + 2 * wp) (u8 : Vv = kr - 2 * x) (u9 : chg = 1024 * blocks) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = chg + H) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th + 2) (u16 : m ≤ 2 * th) (u17 : o = 2 * e2 + zz) (u18 : pb = 0) (u19 : sc = k + R - g1) (u20 : th - m - 1 - a = 2 * R) (u21 : th = o + 2 * g) (u22 : x = e2 + wp) (u23 : zd = 0) (u24 : zz = 1) : False := by
  first
  | omega
  | rcases (show blocks ≤ (0:ℤ) ∨ (1:ℤ) ≤ blocks by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]
    · rcases (show R ≤ (-511:ℤ) ∨ (-510:ℤ) ≤ R by omega) with split1|split1
      · rcases (show x ≤ (511:ℤ) ∨ (512:ℤ) ≤ x by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2]
        · rcases (show blocks ≤ (1:ℤ) ∨ (2:ℤ) ≤ blocks by omega) with split3|split3
          · rcases (show a ≤ (0:ℤ) ∨ (1:ℤ) ≤ a by omega) with split4|split4
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4]
            · rcases (show az ≤ (511:ℤ) ∨ (512:ℤ) ≤ az by omega) with split5|split5
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5]
              · rcases (show x ≤ (512:ℤ) ∨ (513:ℤ) ≤ x by omega) with split6|split6
                · rcases (show R ≤ (-514:ℤ) ∨ (-513:ℤ) ≤ R by omega) with split7|split7
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7]
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7]
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1]

private theorem transportLeaf229 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az blocks : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ th - ep - h - 1) (u4 : 0 ≤ zd) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * H ≤ g1) (u7 : 2 * ep - 2 ≤ k) (u8 : 2 * pb - (th - ep - h - 1) = 0) (u9 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u10 : H = 512) (u11 : P = e2 + 2 * wp) (u12 : Vv = kr - 2 * x) (u13 : chg = 1024 * blocks) (u14 : fw = wp + (R - g1)) (u15 : g - 1 - R - pb ≤ P) (u16 : g1 = chg + H) (u17 : k = 2 * kr) (u18 : loss = -(o + 2 * fw)) (u19 : loss ≤ 2 * m - th + 2) (u20 : o = 2 * e2 + zz) (u21 : sc = k + R - g1) (u22 : th - m - 1 - a = 2 * R) (u23 : th = o + 2 * g) (u24 : wp = g + zd) (u25 : x = e2 + wp) (u26 : zz = 1) : False := by
  first
  | omega
  | rcases (show blocks ≤ (0:ℤ) ∨ (1:ℤ) ≤ blocks by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0]
    · rcases (show zd ≤ (0:ℤ) ∨ (1:ℤ) ≤ zd by omega) with split1|split1
      · rcases (show az ≤ (511:ℤ) ∨ (512:ℤ) ≤ az by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1, split2]
        · rcases (show x ≤ (511:ℤ) ∨ (512:ℤ) ≤ x by omega) with split3|split3
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1, split2, split3]
          · rcases (show blocks ≤ (1:ℤ) ∨ (2:ℤ) ≤ blocks by omega) with split4|split4
            · rcases (show pb ≤ (0:ℤ) ∨ (1:ℤ) ≤ pb by omega) with split5|split5
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1, split2, split3, split4, split5]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1, split2, split3, split4, split5]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1, split2, split3, split4]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, split0, split1]

private theorem transportLeaf230 {a h o g1 yd wp m yy zz e2 k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ m) (u4 : 0 ≤ yd) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * H ≤ g1) (u7 : 2 * ep - 2 ≤ k) (u8 : H = 512) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g1 - H ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2) (u14 : o = 2 * e2 + zz) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf231 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ g) (u3 : 0 ≤ zd) (u4 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * H ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : H = 512) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 - H ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf232 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * H ≤ g1) (u7 : 2 * ep - 2 ≤ k) (u8 : H = 512) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 - H ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem lossIFixed9R22_exterior_int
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
    (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 0 ∧ zz = 1) ∨ (g1 = H ∧ zd = 0 ∧ zz = 0) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 0)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) (rho dn blocks : ℤ) (hfixed : H = 512) (haz : az = 32 * rho) (hden : zd = 512 * dn) (hch : chg = 1024 * blocks) (hpar : g1 = chg ∨ g1 = chg + H) :
    48 * (g1 - R) ≤ 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) := by
  by_contra! bad
  have badI : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩ | ⟨hg1c3x0,hg1c3x1,hg1c3x2⟩
  · rcases hpar with hpar0x0 | hpar1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf0 hep0 hg hg1_0 hm ho hzd badI hdl hpeq hpar0x0 hloss hsc0x1 hsf hcr0x0 hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf1 hep0 hg hg1_0 ho hzd badI hdl hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hwr hcr0x0 hDeq hg1c0x1
          · exact transportLeaf2 hep0 hg hh hzd badI hdl hff hpeq hg1c0x0 hpar0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf3 hep0 hg1_0 hm ho hwp badI hdl hpeq hpar0x0 hloss hsc0x1 hsf hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf4 hep0 hg1_0 hh ho hwp badI hdl hff hpe0x1 hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hDeq hyy1 hg1c0x1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf5 hep0 ha hg1_0 badI hdl hcf hpeq hmp hpar0x0 hloss hsc1x1 hmcap hsf hpb0x1 hpe1x0 hwr hDeq hg1c0x1
            · exact transportLeaf6 hep0 hh ho hpb1x0 hwp badI hdl hpb1x1 hcf hpeq hmp hg1c0x0 hpar0x0 hloss hsc1x1 hsf hwr hDeq hg1c0x1
            · exact transportLeaf7 hep0 hg1_0 hh ho hpb2x0 hyd badI hdl hpb2x1 hcf hff hpeq hmp hpar0x0 hloss hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf8 hep0 hg hg1_0 hm ho hzd badI hdl hpeq hcr2x1 hpar0x0 hloss hsc0x1 hsf hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf9 hep0 hP hg1_0 hh ho badI hdl hcf hff hpe0x1 hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hDeq hyy1 hg1c0x1
          · exact transportLeaf10 hep0 hg hh ho hzd badI hdl hff hpeq hcr2x1 hg1c0x0 hpar0x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
    · exact transportLeaf11 hchg hfixed hg1c0x0 hpar1x0
  · rcases hpar with hpar0x0 | hpar1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf12 hep0 hm hzd badI hdl hsc0x0 hratio hVeq hpeq hg1c1x0 hpar0x0 hdeq hloss hsc0x1 hsf hSeq hwr hcr0x0 hDeq hg1c1x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf13 hep0 hzd badI hdl hpe0x0 hpeq hg1c1x0 hpar0x0 hloss hsc1x1 hsf hwr hsc1x0 hcr0x0 hDeq hg1c1x1
          · exact transportLeaf14 hep0 hh hwp hzd badI hdl hratio hVeq hff haz hpeq hg1c1x0 hpar0x0 hdeq hloss hmcap hsf hSeq hpe1x0 hwr hsc1x0 hcr0x0 hDeq hyy1 hg1c1x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf15 hep0 hg1_0 hm ho hwp badI hdl hratio hVeq hpeq hpar0x0 hdeq hloss hsc0x1 hsf hSeq hDeq hden hg1c1x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf16 hep0 hh ho hyd badI hdl hratio hVeq hff hpe0x1 hpe0x0 hpeq hg1c1x0 hpar0x0 hdeq hloss hsf hSeq hwr hsc1x0 hcr1x0 hDeq hyy1 hden hg1c1x1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf17 hep0 ho hwp badI hdl hcf hpeq hmp hg1c1x0 hpar0x0 hloss hmcap hsf hpb0x1 hwr hsc1x0 hDeq hg1c1x1
            · exact transportLeaf18 hep0 hh ho hpb1x0 hyy0 badI hdl hpb1x1 hcf hff hpeq hmp hg1c1x0 hpar0x0 hloss hsf hpe1x0 hwr hsc1x0 hDeq hg1c1x1
            · exact transportLeaf19 hep0 hh ho hpb2x0 hyy0 badI hdl hpb2x1 hcf hff hpeq hmp hg1c1x0 hpar0x0 hloss hsf hpe1x0 hwr hsc1x0 hDeq hg1c1x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf20 hep0 hm hzd badI hdl hsc0x0 hratio hVeq hpeq hcr2x1 hg1c1x0 hpar0x0 hdeq hloss hsc0x1 hsf hSeq hwr hDeq hg1c1x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf21 hep0 hzd badI hdl hpe0x0 hpeq hcr2x1 hg1c1x0 hpar0x0 hloss hsc1x1 hsf hwr hsc1x0 hDeq hg1c1x1
          · exact transportLeaf22 hep0 hg hh hzd badI hdl hratio hVeq hff haz hpeq hcr2x1 hg1c1x0 hpar0x0 hdeq hloss hmcap hsf hSeq hpe1x0 hwr hsc1x0 hDeq hyy1 hg1c1x1
    · exact transportLeaf11 hchg hfixed hg1c1x0 hpar1x0
  · rcases hpar with hpar0x0 | hpar1x0
    · exact transportLeaf23 hfixed hch hg1c2x0 hpar0x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf24 hep0 hg hm ho hzd badI hdl hpeq hchgLo hg1c2x0 hloss hsc0x1 hsf hcr0x0 hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf25 hep0 hchg hzd badI hdl hpe0x0 hpeq hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf26 hep0 ha badI hdl hratio hfixed hcf hVeq haz hpeq hmp hchgLo hg1c2x0 hdeq hloss hsc1x1 hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x1 hg1c2x2
            · exact transportLeaf27 hep0 ha hh badI hdl hpb1x1 hratio hfixed hcf hVeq haz hpeq hmp hchgLo hg1c2x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x1 hg1c2x2
            · exact transportLeaf28 hep0 ha hh hpb2x0 hzd badI hdl hpb2x1 hratio hfixed hcf hVeq haz hpeq hmp hchgLo hg1c2x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf29 hep0 hP hm ho badI hdl hcf hpeq hchgLo hg1c2x0 hloss hsc0x1 hsf hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf30 hep0 hh ho hyd badI hdl hfixed hff hpe0x1 hpe0x0 hpeq hchgLo hg1c2x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf31 hep0 hh ho hyd badI hdl hfixed hcf hff hpeq hmp hchgLo hg1c2x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf32 hep0 hchg hh ho hyd badI hdl hpb1x1 hfixed hcf hff hpeq hmp hg1c2x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf33 hep0 hchg hh ho hyd badI hdl hpb2x1 hfixed hcf hff hpeq hmp hg1c2x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf29 hep0 hP hm ho badI hdl hcf hpeq hchgLo hg1c2x0 hloss hsc0x1 hsf hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf34 hep0 hg ho hzd badI hdl hpe0x0 hpeq hcr2x1 hchgLo hg1c2x0 hloss hsc1x1 hsf hwr hDeq hg1c2x2
          · exact transportLeaf35 hep0 hh ho hyd hzd badI hdl hfixed hff hpeq hcr2x0 hcr2x1 hchgLo hg1c2x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c2x2
  · rcases hpar with hpar0x0 | hpar1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf36 hep0 hg hm ho hzd badI hg1c3x0 hdl hfixed hpeq hpar0x0 hloss hsc0x1 hsf hcr0x0 hDeq hg1c3x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf37 hep0 hzd badI hg1c3x0 hdl hfixed hpe0x0 hpeq hpar0x0 hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c3x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf38 hep0 hzd badI hg1c3x0 hdl hfixed hcf hpeq hmp hpar0x0 hloss hsc1x1 hmcap hsf hpb0x1 hwr hcr0x0 hDeq hg1c3x2
            · exact transportLeaf39 hep0 hh hzd badI hg1c3x0 hdl hpb1x1 hfixed hcf hpeq hmp hpar0x0 hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c3x2
            · exact transportLeaf40 hep0 hh hzd badI hg1c3x0 hdl hpb2x1 hfixed hcf hpeq hmp hpar0x0 hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c3x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf41 hep0 hm ho hyd badI hg1c3x0 hdl hfixed hpeq hpar0x0 hloss hsc0x1 hsf hcr1x0 hDeq hg1c3x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf42 hep0 hh ho hyd badI hg1c3x0 hdl hfixed hff hpe0x1 hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c3x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf43 hep0 hh ho hyd badI hg1c3x0 hdl hfixed hcf hff hpeq hmp hpar0x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c3x2
            · exact transportLeaf44 hep0 hh ho hyd badI hg1c3x0 hdl hpb1x1 hfixed hcf hff hpeq hmp hpar0x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c3x2
            · exact transportLeaf45 hep0 hh ho hyd badI hg1c3x0 hdl hpb2x1 hfixed hcf hff hpeq hmp hpar0x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c3x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf46 hep0 hP hm ho badI hg1c3x0 hdl hfixed hcf hpeq hpar0x0 hloss hsc0x1 hsf hDeq hg1c3x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf47 hep0 hg ho hzd badI hg1c3x0 hdl hfixed hpe0x0 hpeq hcr2x1 hpar0x0 hloss hsc1x1 hsf hwr hDeq hg1c3x2
          · exact transportLeaf48 hep0 hh ho hyd hzd badI hg1c3x0 hdl hfixed hff hpeq hcr2x0 hcr2x1 hpar0x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c3x2
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf49 hep0 hg hm ho hzd badI hg1c3x0 hdl hfixed hpeq hchgLo hloss hsc0x1 hsf hcr0x0 hDeq hg1c3x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf50 hep0 hg ho hzd badI hg1c3x0 hdl hfixed hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hwr hcr0x0 hDeq hg1c3x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf51 hep0 ha badI hg1c3x0 hdl hfixed hcf hch hpeq hmp hpar1x0 hloss hsc1x1 hsf hpb0x1 hpe1x0 hwr hcr0x0 hDeq hg1c3x1 hg1c3x2
            · exact transportLeaf52 hep0 ha hh badI hg1c3x0 hdl hpb1x1 hfixed hcf hch hpeq hmp hpar1x0 hloss hsc1x1 hsf hpe1x0 hwr hcr0x0 hDeq hg1c3x1 hg1c3x2
            · exact transportLeaf53 hep0 ha hh badI hg1c3x0 hdl hpb2x1 hfixed hcf hch hpeq hmp hpar1x0 hloss hsc1x1 hsf hpe1x0 hwr hcr0x0 hDeq hg1c3x1 hg1c3x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf54 hep0 hm ho hyd badI hg1c3x0 hdl hfixed hpeq hchgLo hloss hsc0x1 hsf hcr1x0 hDeq hg1c3x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf55 hep0 hh ho hyd badI hg1c3x0 hdl hfixed hff hpe0x1 hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c3x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf56 hep0 hh ho hyd badI hg1c3x0 hdl hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c3x2
            · exact transportLeaf57 hep0 hh ho hyd badI hg1c3x0 hdl hpb1x1 hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c3x2
            · exact transportLeaf58 hep0 hh ho hyd badI hg1c3x0 hdl hpb2x1 hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c3x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf59 hep0 hP hm ho badI hg1c3x0 hdl hfixed hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c3x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf60 hep0 hg ho hzd badI hg1c3x0 hdl hfixed hpe0x0 hpeq hcr2x1 hchgLo hloss hsc1x1 hsf hwr hDeq hg1c3x2
          · exact transportLeaf61 hep0 hh ho hyd hzd badI hg1c3x0 hdl hfixed hff hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c3x2

private theorem lossIFixed9R22_high_int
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
    (hres : 0 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) (rho dn blocks : ℤ) (hfixed : H = 512) (haz : az = 32 * rho) (hden : zd = 512 * dn) (hch : chg = 1024 * blocks) (hpar : g1 = chg ∨ g1 = chg + H) :
    48 * (g1 - R) ≤ 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) := by
  by_contra! bad
  have badI : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hpar with hpar0x0 | hpar1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf0 hep0 hg hg1_0 hm ho hzd badI hdl hpeq hpar0x0 hloss hsc0x1 hsf hcr0x0 hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf62 hep0 hg hg1_0 hh ho hzd badI hdl hff hpe0x1 hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hcr0x0 hDeq hyy1 hg1c0x1
          · exact transportLeaf63 hep0 hg1_0 hzd badI hdl ha hpeq hpar0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf3 hep0 hg1_0 hm ho hwp badI hdl hpeq hpar0x0 hloss hsc0x1 hsf hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf4 hep0 hg1_0 hh ho hwp badI hdl hff hpe0x1 hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hDeq hyy1 hg1c0x1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf64 hep0 hg1_0 ho hyd badI hdl hcf ha hpeq hmp hpar0x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hg1c0x1
            · exact transportLeaf65 hep0 hP hh ho badI hdl hpb1x1 hcf ha hpeq hmp hg1c0x0 hpar0x0 hloss hmcap hsf hpe1x0 hwr hDeq hg1c0x1
            · exact transportLeaf66 hep0 hP hh ho badI hdl hpb2x1 hcf ha hpeq hmp hg1c0x0 hpar0x0 hloss hmcap hsf hpe1x0 hwr hDeq hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf67 hep0 hP hg1_0 hm ho badI hdl hcf hpeq hpar0x0 hloss hsc0x1 hsf hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf9 hep0 hP hg1_0 hh ho badI hdl hcf hff hpe0x1 hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hDeq hyy1 hg1c0x1
          · exact transportLeaf68 hep0 hg1_0 hzd badI hdl ha hpeq hcr2x1 hpar0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hg1c0x1
    · exact transportLeaf11 hchg hfixed hg1c0x0 hpar1x0
  · rcases hpar with hpar0x0 | hpar1x0
    · exact transportLeaf23 hfixed hch hg1c1x0 hpar0x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf69 hep0 hm hzd badI hdl hsc0x0 hratio hVeq hpeq hg1c1x0 hpar1x0 hdeq hloss hsc0x1 hsf hSeq hwr hcr0x0 hDeq hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf70 hep0 hzd badI hdl hpe0x0 hpeq hchgLo hg1c1x0 hloss hsc1x1 hsf hwr hsc1x0 hcr0x0 hDeq hg1c1x2
          · exact transportLeaf71 hep0 hzd badI hdl hratio hfixed hVeq ha haz hpeq hchgLo hg1c1x0 hdeq hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf72 hep0 hm ho hyd badI hdl hfixed hpeq hchgLo hg1c1x0 hloss hsc0x1 hsf hcr1x0 hDeq hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf73 hep0 hh ho hyd badI hdl hfixed hff hpe0x1 hpe0x0 hpeq hchgLo hg1c1x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c1x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf74 hep0 hh ho hyd badI hdl hfixed hcf hff hpeq hmp hchgLo hg1c1x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
            · exact transportLeaf75 hep0 hh ho hyd badI hdl hpb1x1 hfixed hcf hff hpeq hmp hchgLo hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
            · exact transportLeaf76 hep0 hchg hh ho hyd badI hdl hpb2x1 hfixed hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf77 hep0 hm ho hyd badI hdl hfixed hpeq hcr2x0 hcr2x1 hchgLo hg1c1x0 hloss hsc0x1 hsf hDeq hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf78 hep0 ho hyd hzd badI hdl hfixed hpe0x0 hpeq hcr2x0 hcr2x1 hchgLo hg1c1x0 hloss hsc1x1 hsf hwr hDeq hg1c1x2
          · exact transportLeaf79 hep0 hh ho hyd hzd badI hdl hfixed hff hpeq hcr2x0 hcr2x1 hchgLo hg1c1x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c1x2
  · rcases hpar with hpar0x0 | hpar1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf80 hep0 hP hm ho badI hg1c2x0 hdl hfixed hcf hpeq hpar0x0 hloss hsc0x1 hsf hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf81 hep0 hzd badI hg1c2x0 hdl hfixed hpe0x0 hpeq hpar0x0 hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c2x2
          · exact transportLeaf82 hres hzd badI hg1c2x0 hfixed ha hpeq hpar0x0 hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf80 hep0 hP hm ho badI hg1c2x0 hdl hfixed hcf hpeq hpar0x0 hloss hsc0x1 hsf hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf83 hep0 hh ho hyd badI hg1c2x0 hdl hfixed hff hpe0x1 hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf84 hep0 hh ho hyd badI hg1c2x0 hdl hfixed hcf hff hpeq hmp hpar0x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf85 hep0 hh ho hyd badI hg1c2x0 hdl hpb1x1 hfixed hcf hff hpeq hmp hpar0x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf86 hep0 hh ho hyd badI hg1c2x0 hdl hpb2x1 hfixed hcf hff hpeq hmp hpar0x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf80 hep0 hP hm ho badI hg1c2x0 hdl hfixed hcf hpeq hpar0x0 hloss hsc0x1 hsf hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf87 hep0 hg ho hzd badI hg1c2x0 hdl hfixed hpe0x0 hpeq hcr2x1 hpar0x0 hloss hsc1x1 hsf hwr hDeq hg1c2x2
          · exact transportLeaf88 hep0 ho hyd hzd badI hg1c2x0 hdl hfixed ha hpeq hcr2x0 hcr2x1 hpar0x0 hloss hmcap hsf hpe1x0 hwr hDeq hg1c2x2
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf89 hep0 hP hm ho badI hg1c2x0 hdl hfixed hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf90 hep0 hP ho hzd badI hg1c2x0 hdl hfixed hcf hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hwr hcr0x0 hDeq hg1c2x2
          · exact transportLeaf91 hep0 hzd badI hg1c2x0 hdl hfixed ha hch hpeq hpar1x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf92 hep0 hm ho hyd badI hg1c2x0 hdl hfixed hpeq hchgLo hloss hsc0x1 hsf hcr1x0 hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf93 hep0 hh ho hyd badI hg1c2x0 hdl hfixed hff hpe0x1 hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf94 hep0 hh ho hyd badI hg1c2x0 hdl hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf95 hep0 hh ho hyd badI hg1c2x0 hdl hpb1x1 hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf96 hep0 hh ho hyd badI hg1c2x0 hdl hpb2x1 hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf97 hP hres hh ho badI hg1c2x0 hfixed hcf hff hpeq hchgLo hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf98 hep0 hg ho hzd badI hg1c2x0 hdl hfixed hpe0x0 hpeq hcr2x1 hchgLo hloss hsc1x1 hsf hwr hDeq hg1c2x2
          · exact transportLeaf99 hep0 ho hyd hzd badI hg1c2x0 hdl hfixed ha hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hpe1x0 hwr hDeq hg1c2x2

private theorem lossIFixed9R22_exception_int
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
    (hres : 0 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) (rho dn blocks : ℤ) (hfixed : H = 512) (haz : az = 32 * rho) (hden : zd = 512 * dn) (hch : chg = 1024 * blocks) (hpar : g1 = chg ∨ g1 = chg + H) :
    48 * (g1 - R) ≤ 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) := by
  by_contra! bad
  have badI : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hpar with hpar0x0 | hpar1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf0 hep0 hg hg1_0 hm ho hzd badI hdl hpeq hpar0x0 hloss hsc0x1 hsf hcr0x0 hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf62 hep0 hg hg1_0 hh ho hzd badI hdl hff hpe0x1 hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hcr0x0 hDeq hyy1 hg1c0x1
          · exact transportLeaf2 hep0 hg hh hzd badI hdl hff hpeq hg1c0x0 hpar0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf3 hep0 hg1_0 hm ho hwp badI hdl hpeq hpar0x0 hloss hsc0x1 hsf hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf4 hep0 hg1_0 hh ho hwp badI hdl hff hpe0x1 hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hDeq hyy1 hg1c0x1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf100 hep0 hg ho ha badI hdl hcf hpeq hmp hg1c0x0 hpar0x0 hloss hsc1x1 hsf hpb0x1 hpe1x0 hwr hDeq hg1c0x1
            · exact transportLeaf101 hep0 hg hg1_0 hh ho ha badI hdl hpb1x1 hcf hpeq hmp hpar0x0 hloss hsc1x1 hsf hpe1x0 hwr hDeq hg1c0x1
            · exact transportLeaf102 hep0 hg1_0 hh hpb2x0 ha badI hdl hpb2x1 hcf hpeq hmp hpar0x0 hloss hsc1x1 hsf hpe1x0 hwr hDeq hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf67 hep0 hP hg1_0 hm ho badI hdl hcf hpeq hpar0x0 hloss hsc0x1 hsf hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf9 hep0 hP hg1_0 hh ho badI hdl hcf hff hpe0x1 hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hDeq hyy1 hg1c0x1
          · exact transportLeaf103 hep0 hg hh hzd badI hdl hff hpeq hcr2x1 hg1c0x0 hpar0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
    · exact transportLeaf11 hchg hfixed hg1c0x0 hpar1x0
  · rcases hpar with hpar0x0 | hpar1x0
    · exact transportLeaf23 hfixed hch hg1c1x0 hpar0x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf69 hep0 hm hzd badI hdl hsc0x0 hratio hVeq hpeq hg1c1x0 hpar1x0 hdeq hloss hsc0x1 hsf hSeq hwr hcr0x0 hDeq hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf70 hep0 hzd badI hdl hpe0x0 hpeq hchgLo hg1c1x0 hloss hsc1x1 hsf hwr hsc1x0 hcr0x0 hDeq hg1c1x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf104 hep0 ha badI hdl hratio hfixed hcf hVeq haz hpeq hmp hchgLo hg1c1x0 hdeq hloss hsc1x1 hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x1 hg1c1x2
            · exact transportLeaf105 hep0 hh hzd ha badI hdl hpb1x1 hratio hfixed hcf hVeq haz hpeq hmp hchgLo hg1c1x0 hdeq hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
            · exact transportLeaf106 hep0 hh hpb2x0 hzd ha badI hdl hpb2x1 hratio hfixed hcf hVeq haz hpeq hmp hchgLo hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf107 hep0 hh hm hyd ha badI hdl hfixed hff hpeq hchgLo hg1c1x0 hloss hsc0x1 hsf hcr1x0 hDeq hyy1 hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf73 hep0 hh ho hyd badI hdl hfixed hff hpe0x1 hpe0x0 hpeq hchgLo hg1c1x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c1x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf74 hep0 hh ho hyd badI hdl hfixed hcf hff hpeq hmp hchgLo hg1c1x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
            · exact transportLeaf75 hep0 hh ho hyd badI hdl hpb1x1 hfixed hcf hff hpeq hmp hchgLo hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
            · exact transportLeaf108 hep0 hh ho hyd badI hdl hpb2x1 hfixed hcf hff hpeq hmp hchgLo hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf77 hep0 hm ho hyd badI hdl hfixed hpeq hcr2x0 hcr2x1 hchgLo hg1c1x0 hloss hsc0x1 hsf hDeq hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf109 hep0 hh hyd hzd ha badI hdl hfixed hff hpe0x0 hpeq hcr2x0 hcr2x1 hchgLo hg1c1x0 hloss hsc1x1 hsf hwr hDeq hyy1 hg1c1x2
          · exact transportLeaf110 hep0 hh hyd hzd ha badI hdl hfixed hff hpeq hcr2x0 hcr2x1 hchgLo hg1c1x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c1x2
  · rcases hpar with hpar0x0 | hpar1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf80 hep0 hP hm ho badI hg1c2x0 hdl hfixed hcf hpeq hpar0x0 hloss hsc0x1 hsf hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf81 hep0 hzd badI hg1c2x0 hdl hfixed hpe0x0 hpeq hpar0x0 hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf111 hep0 hzd badI hg1c2x0 hdl hfixed hcf hpeq hmp hpar0x0 hloss hsc1x1 hmcap hsf hpb0x1 hwr hcr0x0 hDeq hg1c2x2
            · exact transportLeaf112 hep0 hh hzd badI hg1c2x0 hdl hpb1x1 hfixed hcf hpeq hmp hpar0x0 hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c2x2
            · exact transportLeaf113 hep0 hh hzd badI hg1c2x0 hdl hpb2x1 hfixed hcf hpeq hmp hpar0x0 hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf114 hep0 hh hm hyd ha badI hg1c2x0 hdl hfixed hff hpeq hpar0x0 hloss hsc0x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf83 hep0 hh ho hyd badI hg1c2x0 hdl hfixed hff hpe0x1 hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf84 hep0 hh ho hyd badI hg1c2x0 hdl hfixed hcf hff hpeq hmp hpar0x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf85 hep0 hh ho hyd badI hg1c2x0 hdl hpb1x1 hfixed hcf hff hpeq hmp hpar0x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf86 hep0 hh ho hyd badI hg1c2x0 hdl hpb2x1 hfixed hcf hff hpeq hmp hpar0x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf80 hep0 hP hm ho badI hg1c2x0 hdl hfixed hcf hpeq hpar0x0 hloss hsc0x1 hsf hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf87 hep0 hg ho hzd badI hg1c2x0 hdl hfixed hpe0x0 hpeq hcr2x1 hpar0x0 hloss hsc1x1 hsf hwr hDeq hg1c2x2
          · exact transportLeaf115 hep0 hh ho hyd hzd badI hg1c2x0 hdl hfixed hff hpeq hcr2x0 hcr2x1 hpar0x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c2x2
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf116 hep0 hP hh hm ha badI hg1c2x0 hdl hfixed hcf hff hpeq hchgLo hloss hsc0x1 hsf hDeq hyy1 hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf117 hep0 hzd badI hg1c2x0 hdl hfixed hpe0x0 hpeq hchgLo hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf118 hep0 ha badI hg1c2x0 hdl hratio hfixed hcf hVeq hch hpeq hmp hpar1x0 hdeq hloss hsc1x1 hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x1 hg1c2x2
            · exact transportLeaf119 hep0 hh ha badI hg1c2x0 hdl hpb1x1 hratio hfixed hcf hVeq hch hpeq hmp hpar1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x1 hg1c2x2
            · exact transportLeaf120 hep0 hh ha badI hg1c2x0 hdl hpb2x1 hratio hfixed hcf hVeq hch hpeq hmp hpar1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x1 hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf116 hep0 hP hh hm ha badI hg1c2x0 hdl hfixed hcf hff hpeq hchgLo hloss hsc0x1 hsf hDeq hyy1 hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf93 hep0 hh ho hyd badI hg1c2x0 hdl hfixed hff hpe0x1 hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf94 hep0 hh ho hyd badI hg1c2x0 hdl hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf95 hep0 hh ho hyd badI hg1c2x0 hdl hpb1x1 hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf96 hep0 hh ho hyd badI hg1c2x0 hdl hpb2x1 hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf89 hep0 hP hm ho badI hg1c2x0 hdl hfixed hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf98 hep0 hg ho hzd badI hg1c2x0 hdl hfixed hpe0x0 hpeq hcr2x1 hchgLo hloss hsc1x1 hsf hwr hDeq hg1c2x2
          · exact transportLeaf121 hep0 hh ho hyd hzd badI hg1c2x0 hdl hfixed hff hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c2x2

private theorem lossIFixed9R22_three_int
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
    (hres : 18 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) (rho dn blocks : ℤ) (hfixed : H = 512) (haz : az = 32 * rho) (hden : zd = 512 * dn) (hch : chg = 1024 * blocks) (hpar : g1 = chg ∨ g1 = chg + H) :
    48 * (g1 - R) ≤ 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) := by
  by_contra! bad
  have badI : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (-74) + 1 ≤ 48 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hpar with hpar0x0 | hpar1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf122 hg1_0 hm hzd badI hres ha hpeq hpar0x0 hloss hsc0x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf123 hep0 hm hzd badI hres ha hpe0x1 hpeq hg1c0x0 hpar0x0 hloss hmcap hsf hSeq hwr hcr0x0 hDeq hg1c0x1
          · exact transportLeaf124 hg ho hzd badI hres ha hpeq hg1c0x0 hpar0x0 hloss hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf125 hg1_0 hwp badI hres hh hff ha hpeq hpar0x0 hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf126 hep0 hm hwp badI hres hh hff ha hpe0x1 hpeq hg1c0x0 hpar0x0 hloss hsf hSeq hDeq hyy1 hg1c0x1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf127 hwp badI hres hh hcf hff ha hpeq hmp hg1c0x0 hpar0x0 hloss hmcap hsf hpb0x1 hSeq hpe1x0 hwr hDeq hyy1 hg1c0x1
            · exact transportLeaf128 hep0 hwp badI hres hpb1x1 hh hcf hff ha hpeq hmp hg1c0x0 hpar0x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c0x1
            · exact transportLeaf129 hep0 hwp badI hres hpb2x1 hh hcf hff ha hpeq hmp hg1c0x0 hpar0x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf130 hg1_0 hm hwp hzd badI hres hh hff hpeq hcr2x1 hpar0x0 hloss hsc0x1 hmcap hsf hSeq hwr hDeq hyy1 hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf131 hep0 hg hg1_0 hzd badI hres hh hff hpe0x0 hpeq hcr2x1 hpar0x0 hloss hsc1x1 hmcap hsf hSeq hwr hDeq hyy1 hg1c0x1
          · exact transportLeaf132 hep0 hwp hzd badI hdl hh hff hpeq hcr2x1 hg1c0x0 hpar0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
    · exact transportLeaf11 hchg hfixed hg1c0x0 hpar1x0
  · rcases hpar with hpar0x0 | hpar1x0
    · exact transportLeaf23 hfixed hch hg1c1x0 hpar0x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf133 hm hzd badI hres ha hpeq hchgLo hg1c1x0 hloss hsc0x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf134 hep0 hzd badI hres ha hpe0x0 hpeq hchgLo hg1c1x0 hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c1x2
          · exact transportLeaf135 hzd badI hres hratio hfixed hVeq ha haz hpeq hg1c1x0 hpar1x0 hdeq hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf136 hep0 hm hyd badI hdl hh hfixed hff ha hpeq hchgLo hg1c1x0 hloss hsc0x1 hsf hcr1x0 hDeq hyy1 hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf137 hep0 ho hyd badI hdl hh hfixed hff hpe0x1 hpe0x0 hpeq hchgLo hg1c1x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c1x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf138 hep0 ho hyd badI hdl hh hfixed hcf hff hpeq hmp hchgLo hg1c1x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
            · exact transportLeaf139 hep0 ho hyd badI hdl hpb1x1 hh hfixed hcf hff hpeq hmp hchgLo hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
            · exact transportLeaf140 hep0 ho hyd badI hdl hpb2x1 hh hfixed hcf hff hpeq hmp hchgLo hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf141 hep0 hm hyd badI hdl hh hfixed hff ha hpeq hcr2x0 hcr2x1 hchgLo hg1c1x0 hloss hsc0x1 hsf hDeq hyy1 hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf142 hep0 hyd hzd badI hres hh hfixed hff hpe0x0 hpeq hcr2x0 hcr2x1 hchgLo hg1c1x0 hloss hsc1x1 hmcap hsf hSeq hwr hDeq hyy1 hg1c1x2
          · exact transportLeaf143 hep0 hyd hzd badI hdl hh hfixed hff ha hpeq hcr2x0 hcr2x1 hchgLo hg1c1x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c1x2
  · rcases hpar with hpar0x0 | hpar1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf144 hep0 hg hm ho hzd badI hg1c2x0 hdl hfixed hpeq hpar0x0 hloss hsc0x1 hsf hcr0x0 hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf145 hep0 hg ho hzd badI hres hg1c2x0 hh hfixed hff hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf146 hep0 hzd badI hg1c2x0 hdl hfixed ha hpeq hpar0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf147 hep0 hm ho hyd badI hg1c2x0 hdl hfixed hpeq hpar0x0 hloss hsc0x1 hsf hcr1x0 hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf148 hep0 ho hyd badI hg1c2x0 hdl hh hfixed hff hpe0x1 hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf149 hep0 ho hyd badI hg1c2x0 hdl hh hfixed hcf hff hpeq hmp hpar0x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf150 hep0 ho hyd badI hg1c2x0 hdl hpb1x1 hh hfixed hcf hff hpeq hmp hpar0x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf151 hep0 ho hyd badI hg1c2x0 hdl hpb2x1 hh hfixed hcf hff hpeq hmp hpar0x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf152 hep0 hP hm ho badI hg1c2x0 hdl hfixed hcf hpeq hpar0x0 hloss hsc0x1 hsf hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf153 hep0 hg ho hzd badI hres hg1c2x0 hh hfixed hff hpe0x0 hpeq hcr2x1 hpar0x0 hloss hsc1x1 hsf hSeq hwr hDeq hyy1 hg1c2x2
          · exact transportLeaf154 hep0 hyd hzd badI hg1c2x0 hdl hh hfixed hff ha hpeq hcr2x0 hcr2x1 hpar0x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c2x2
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf155 hep0 hP hm ho badI hg1c2x0 hdl hfixed hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf156 hep0 hg hzd badI hres hg1c2x0 hh hfixed hff hpe0x0 hpeq hchgLo hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf157 hzd badI hres hg1c2x0 hfixed ha hch hpeq hpar1x0 hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf158 hep0 hm ho hyd badI hg1c2x0 hdl hfixed hpeq hchgLo hloss hsc0x1 hsf hcr1x0 hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf159 hep0 ho hyd badI hg1c2x0 hdl hh hfixed hff hpe0x1 hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf160 hep0 ho hyd badI hg1c2x0 hdl hh hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf161 hep0 ho hyd badI hg1c2x0 hdl hpb1x1 hh hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf162 hep0 ho hyd badI hg1c2x0 hdl hpb2x1 hh hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf155 hep0 hP hm ho badI hg1c2x0 hdl hfixed hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf163 hep0 hg ho hzd badI hres hg1c2x0 hh hfixed hff hpe0x0 hpeq hcr2x1 hchgLo hloss hsc1x1 hsf hSeq hwr hDeq hyy1 hg1c2x2
          · exact transportLeaf164 hep0 hyd hzd badI hg1c2x0 hdl hh hfixed hff ha hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c2x2

private theorem lossIFixed9R22_one_int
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
    (hres : -10 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) (rho dn blocks : ℤ) (hfixed : H = 512) (haz : az = 32 * rho) (hden : zd = 512 * dn) (hch : chg = 1024 * blocks) (hpar : g1 = chg ∨ g1 = chg + H) :
    48 * (g1 - R) ≤ 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) := by
  by_contra! bad
  have badI : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hpar with hpar0x0 | hpar1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf165 hep0 hg1_0 hm hzd badI hdl hpeq hpar0x0 hloss hsc0x1 hmcap hsf hwr hcr0x0 hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf166 hep0 hg1_0 hzd badI hdl hpe0x0 hpeq hpar0x0 hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c0x1
          · exact transportLeaf167 hh hep0 hg hzd badI hdl hff hpeq hg1c0x0 hpar0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf168 ho hep0 hP hm badI hdl hcf hpeq hg1c0x0 hpar0x0 hloss hsc0x1 hsf hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf169 hh ho hep0 hP hg1_0 badI hdl hcf hff hpe0x1 hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hDeq hyy1 hg1c0x1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf170 ho hep0 hP hm badI hdl hcf hpeq hmp hg1c0x0 hpar0x0 hloss hmcap hsf hpb0x1 hwr hDeq hg1c0x1
            · exact transportLeaf171 hh ho hep0 hP hm badI hdl hpb1x1 hcf hpeq hmp hg1c0x0 hpar0x0 hloss hsf hwr hDeq hg1c0x1
            · exact transportLeaf172 hh ho hep0 hm hyd badI hdl hpb2x1 hcf hpeq hmp hg1c0x0 hpar0x0 hloss hsf hwr hcr1x0 hDeq hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf173 hep0 hg1_0 hm hzd badI hdl hpeq hcr2x1 hpar0x0 hloss hsc0x1 hmcap hsf hwr hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf174 hep0 hg1_0 hzd badI hdl hpe0x0 hpeq hcr2x1 hpar0x0 hloss hsc1x1 hmcap hsf hwr hDeq hg1c0x1
          · exact transportLeaf175 hh hep0 hg hzd badI hdl hff hpeq hcr2x1 hg1c0x0 hpar0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
    · exact transportLeaf11 hchg hfixed hg1c0x0 hpar1x0
  · rcases hpar with hpar0x0 | hpar1x0
    · exact transportLeaf23 hfixed hch hg1c1x0 hpar0x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf176 hep0 hm hzd badI hdl hsc0x0 hratio hVeq hpeq hg1c1x0 hpar1x0 hdeq hloss hsc0x1 hsf hSeq hwr hcr0x0 hDeq hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf177 hep0 hzd badI hdl hpe0x0 hpeq hchgLo hg1c1x0 hloss hsc1x1 hsf hwr hsc1x0 hcr0x0 hDeq hg1c1x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf178 hep0 ha hzd badI hdl hratio hfixed hcf hVeq haz hpeq hmp hg1c1x0 hpar1x0 hdeq hloss hsc1x1 hmcap hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
            · exact transportLeaf179 hh hres hep0 ha hpb1x0 hzd badI hpb1x1 hratio hfixed hcf hVeq haz hpeq hmp hg1c1x0 hpar1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
            · exact transportLeaf180 hh hres hep0 ha hpb2x0 hzd badI hpb2x1 hratio hfixed hcf hVeq haz hpeq hmp hg1c1x0 hpar1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf181 ho hep0 hm hyd badI hdl hfixed hpeq hchgLo hg1c1x0 hloss hsc0x1 hsf hcr1x0 hDeq hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf182 hh ho hep0 hyd badI hdl hfixed hff hpe0x1 hpe0x0 hpeq hchgLo hg1c1x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c1x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf183 hh ho hep0 hchg hyd badI hdl hfixed hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
            · exact transportLeaf184 hh ho hep0 hchg hyd badI hdl hpb1x1 hfixed hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
            · exact transportLeaf185 hh ho hep0 hchg hyd badI hdl hpb2x1 hfixed hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf186 ho hep0 hm hyd badI hdl hfixed hpeq hcr2x0 hcr2x1 hchgLo hg1c1x0 hloss hsc0x1 hsf hDeq hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf187 hh hep0 ha hyd hzd badI hdl hfixed hff hpe0x0 hpeq hcr2x0 hcr2x1 hchgLo hg1c1x0 hloss hsc1x1 hsf hwr hDeq hyy1 hg1c1x2
          · exact transportLeaf188 hh hep0 ha hchg hyd hzd badI hdl hfixed hff hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c1x2
  · rcases hpar with hpar0x0 | hpar1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf189 hh hep0 hP ha hm badI hg1c2x0 hdl hfixed hcf hff hpeq hpar0x0 hloss hsc0x1 hsf hDeq hyy1 hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf190 hh hep0 hg hzd badI hg1c2x0 hdl hfixed hff hpe0x1 hpeq hpar0x0 hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hyy1 hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf191 hep0 hzd badI hg1c2x0 hdl hfixed hcf hpeq hmp hpar0x0 hloss hsc1x1 hmcap hsf hpb0x1 hwr hcr0x0 hDeq hg1c2x2
            · exact transportLeaf192 hh hep0 hzd badI hg1c2x0 hdl hpb1x1 hfixed hcf hpeq hmp hpar0x0 hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c2x2
            · exact transportLeaf193 hh ho hep0 ha hg badI hg1c2x0 hdl hpb2x1 hfixed hcf hpeq hmp hpar0x0 hloss hsc1x1 hsf hpe1x0 hwr hDeq hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf194 ho hep0 hm hyd badI hg1c2x0 hdl hfixed hpeq hpar0x0 hloss hsc0x1 hsf hcr1x0 hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf195 hh ho hep0 hyd badI hg1c2x0 hdl hfixed hff hpe0x1 hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf196 hh ho hep0 hyd badI hg1c2x0 hdl hfixed hcf hff hpeq hmp hpar0x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf197 hh ho hep0 hyd badI hg1c2x0 hdl hpb1x1 hfixed hcf hff hpeq hmp hpar0x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf198 hh ho hep0 hyd badI hg1c2x0 hdl hpb2x1 hfixed hcf hff hpeq hmp hpar0x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf199 ho hep0 hP hm badI hg1c2x0 hdl hfixed hcf hpeq hpar0x0 hloss hsc0x1 hsf hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf200 hh hep0 ha hg hzd badI hg1c2x0 hdl hfixed hff hpe0x0 hpeq hcr2x1 hpar0x0 hloss hsc1x1 hsf hwr hDeq hyy1 hg1c2x2
          · exact transportLeaf201 hh hep0 hyd hzd badI hg1c2x0 hdl hfixed hff hpeq hcr2x0 hcr2x1 hpar0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c2x2
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf202 hh hep0 hP ha hm badI hg1c2x0 hdl hfixed hcf hff hpeq hchgLo hloss hsc0x1 hsf hDeq hyy1 hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf203 hep0 hzd badI hg1c2x0 hdl hfixed hpe0x0 hpeq hchgLo hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf204 hres ha badI hg1c2x0 hratio hfixed hcf hVeq hch hpeq hmp hpar1x0 hdeq hloss hsc1x1 hmcap hsf hpb0x1 hSeq hpe1x0 hwr hDeq hg1c2x1 hg1c2x2
            · exact transportLeaf205 hh hres hep0 ha hzd badI hg1c2x0 hpb1x1 hratio hfixed hcf hVeq hch hpeq hmp hpar1x0 hdeq hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
            · exact transportLeaf206 hh hep0 hpb2x0 hyy0 hzd badI hg1c2x0 hdl hpb2x1 hfixed hcf hff hch hpeq hmp hpar1x0 hloss hsc1x1 hsf hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf202 hh hep0 hP ha hm badI hg1c2x0 hdl hfixed hcf hff hpeq hchgLo hloss hsc0x1 hsf hDeq hyy1 hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf207 hh ho hep0 hyd badI hg1c2x0 hdl hfixed hff hpe0x1 hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf208 hh ho hep0 hyd badI hg1c2x0 hdl hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf209 hh ho hep0 hyd badI hg1c2x0 hdl hpb1x1 hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf210 hh ho hep0 hyd badI hg1c2x0 hdl hpb2x1 hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf211 ho hep0 hP hm badI hg1c2x0 hdl hfixed hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf212 hh hep0 ha hg hzd badI hg1c2x0 hdl hfixed hff hpe0x0 hpeq hcr2x1 hchgLo hloss hsc1x1 hsf hwr hDeq hyy1 hg1c2x2
          · exact transportLeaf213 hh hres ha hyd hzd badI hg1c2x0 hfixed hff hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c2x2

private theorem lossIFixed9R22_zero_int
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
    (hres : -11 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) (rho dn blocks : ℤ) (hfixed : H = 512) (haz : az = 32 * rho) (hden : zd = 512 * dn) (hch : chg = 1024 * blocks) (hpar : g1 = chg ∨ g1 = chg + H) :
    48 * (g1 - R) ≤ 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) := by
  by_contra! bad
  have badI : 14 * k + 118 * x + -3 * zz + 4 * chg + (5) * (loss - k) + (56) + 1 ≤ 48 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hpar with hpar0x0 | hpar1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf165 hep0 hg1_0 hm hzd badI hdl hpeq hpar0x0 hloss hsc0x1 hmcap hsf hwr hcr0x0 hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf166 hep0 hg1_0 hzd badI hdl hpe0x0 hpeq hpar0x0 hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c0x1
          · exact transportLeaf167 hh hep0 hg hzd badI hdl hff hpeq hg1c0x0 hpar0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf214 ho hep0 hP hg1_0 hm badI hdl hcf hpeq hpar0x0 hloss hsc0x1 hsf hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf215 hh ho hep0 hP badI hdl hcf hff hpe0x1 hpe0x0 hpeq hpar0x0 hloss hsc1x1 hmcap hsf hDeq hyy1 hg1c0x1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf216 hep0 ha hm badI hdl hcf hpeq hmp hg1c0x0 hpar0x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hDeq hg1c0x1
            · exact transportLeaf217 hh hep0 hP hm badI hdl hpb1x1 hcf hff hpeq hmp hg1c0x0 hpar0x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
            · exact transportLeaf218 hh hep0 hP hwp badI hdl hpb2x1 hcf hff hpeq hmp hg1c0x0 hpar0x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf173 hep0 hg1_0 hm hzd badI hdl hpeq hcr2x1 hpar0x0 hloss hsc0x1 hmcap hsf hwr hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf174 hep0 hg1_0 hzd badI hdl hpe0x0 hpeq hcr2x1 hpar0x0 hloss hsc1x1 hmcap hsf hwr hDeq hg1c0x1
          · exact transportLeaf175 hh hep0 hg hzd badI hdl hff hpeq hcr2x1 hg1c0x0 hpar0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
    · exact transportLeaf11 hchg hfixed hg1c0x0 hpar1x0
  · rcases hpar with hpar0x0 | hpar1x0
    · exact transportLeaf23 hfixed hch hg1c1x0 hpar0x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf176 hep0 hm hzd badI hdl hsc0x0 hratio hVeq hpeq hg1c1x0 hpar1x0 hdeq hloss hsc0x1 hsf hSeq hwr hcr0x0 hDeq hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf219 hep0 hzd badI hdl hpe0x0 hpeq hg1c1x0 hpar1x0 hloss hsc1x1 hsf hwr hsc1x0 hcr0x0 hDeq hg1c1x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf220 hep0 ha badI hdl hratio hfixed hcf hVeq haz hpeq hmp hg1c1x0 hpar1x0 hdeq hloss hsc1x1 hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x1 hg1c1x2
            · exact transportLeaf221 hh hep0 ha badI hdl hpb1x1 hratio hfixed hcf hVeq haz hpeq hmp hchgLo hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x1 hg1c1x2
            · exact transportLeaf222 hh hep0 ha hzd badI hdl hpb2x1 hratio hfixed hcf hVeq haz hpeq hmp hchgLo hg1c1x0 hdeq hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf181 ho hep0 hm hyd badI hdl hfixed hpeq hchgLo hg1c1x0 hloss hsc0x1 hsf hcr1x0 hDeq hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf223 hh ho hep0 hchg hyd badI hdl hfixed hff hpe0x1 hpe0x0 hpeq hg1c1x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c1x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf183 hh ho hep0 hchg hyd badI hdl hfixed hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
            · exact transportLeaf184 hh ho hep0 hchg hyd badI hdl hpb1x1 hfixed hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
            · exact transportLeaf185 hh ho hep0 hchg hyd badI hdl hpb2x1 hfixed hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf186 ho hep0 hm hyd badI hdl hfixed hpeq hcr2x0 hcr2x1 hchgLo hg1c1x0 hloss hsc0x1 hsf hDeq hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf224 ho hep0 hyd hzd badI hdl hfixed hpe0x0 hpeq hcr2x0 hcr2x1 hchgLo hg1c1x0 hloss hsc1x1 hsf hwr hDeq hg1c1x2
          · exact transportLeaf225 hh ho hep0 hchg hyd hzd badI hdl hfixed hff hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c1x2
  · rcases hpar with hpar0x0 | hpar1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf189 hh hep0 hP ha hm badI hg1c2x0 hdl hfixed hcf hff hpeq hpar0x0 hloss hsc0x1 hsf hDeq hyy1 hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf190 hh hep0 hg hzd badI hg1c2x0 hdl hfixed hff hpe0x1 hpeq hpar0x0 hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hyy1 hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf191 hep0 hzd badI hg1c2x0 hdl hfixed hcf hpeq hmp hpar0x0 hloss hsc1x1 hmcap hsf hpb0x1 hwr hcr0x0 hDeq hg1c2x2
            · exact transportLeaf192 hh hep0 hzd badI hg1c2x0 hdl hpb1x1 hfixed hcf hpeq hmp hpar0x0 hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c2x2
            · exact transportLeaf193 hh ho hep0 ha hg badI hg1c2x0 hdl hpb2x1 hfixed hcf hpeq hmp hpar0x0 hloss hsc1x1 hsf hpe1x0 hwr hDeq hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf194 ho hep0 hm hyd badI hg1c2x0 hdl hfixed hpeq hpar0x0 hloss hsc0x1 hsf hcr1x0 hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf226 hh hep0 ha hyd badI hg1c2x0 hdl hfixed hff hpe0x1 hpe0x0 hpeq hpar0x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf196 hh ho hep0 hyd badI hg1c2x0 hdl hfixed hcf hff hpeq hmp hpar0x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf197 hh ho hep0 hyd badI hg1c2x0 hdl hpb1x1 hfixed hcf hff hpeq hmp hpar0x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf198 hh ho hep0 hyd badI hg1c2x0 hdl hpb2x1 hfixed hcf hff hpeq hmp hpar0x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf199 ho hep0 hP hm badI hg1c2x0 hdl hfixed hcf hpeq hpar0x0 hloss hsc0x1 hsf hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf227 ho hep0 hg hzd badI hg1c2x0 hdl hfixed hpe0x0 hpeq hcr2x1 hpar0x0 hloss hsc1x1 hsf hwr hDeq hg1c2x2
          · exact transportLeaf201 hh hep0 hyd hzd badI hg1c2x0 hdl hfixed hff hpeq hcr2x0 hcr2x1 hpar0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c2x2
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf202 hh hep0 hP ha hm badI hg1c2x0 hdl hfixed hcf hff hpeq hchgLo hloss hsc0x1 hsf hDeq hyy1 hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf203 hep0 hzd badI hg1c2x0 hdl hfixed hpe0x0 hpeq hchgLo hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf228 hep0 ha badI hg1c2x0 hdl hratio hfixed hcf hVeq hch hpeq hmp hpar1x0 hdeq hloss hsc1x1 hmcap hsf hpb0x1 hSeq hpe1x0 hwr hDeq hg1c2x1 hg1c2x2
            · exact transportLeaf229 hh hep0 ha hpb1x0 hzd badI hg1c2x0 hdl hpb1x1 hratio hfixed hcf hVeq hch hpeq hmp hpar1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
            · exact transportLeaf206 hh hep0 hpb2x0 hyy0 hzd badI hg1c2x0 hdl hpb2x1 hfixed hcf hff hch hpeq hmp hpar1x0 hloss hsc1x1 hsf hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf230 hh hep0 ha hm hyd badI hg1c2x0 hdl hfixed hff hpeq hchgLo hloss hsc0x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf207 hh ho hep0 hyd badI hg1c2x0 hdl hfixed hff hpe0x1 hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf208 hh ho hep0 hyd badI hg1c2x0 hdl hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf209 hh ho hep0 hyd badI hg1c2x0 hdl hpb1x1 hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf210 hh ho hep0 hyd badI hg1c2x0 hdl hpb2x1 hfixed hcf hff hpeq hmp hchgLo hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf211 ho hep0 hP hm badI hg1c2x0 hdl hfixed hcf hpeq hchgLo hloss hsc0x1 hsf hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf231 ho hep0 hg hzd badI hg1c2x0 hdl hfixed hpe0x0 hpeq hcr2x1 hchgLo hloss hsc1x1 hsf hwr hDeq hg1c2x2
          · exact transportLeaf232 hh hep0 ha hyd hzd badI hg1c2x0 hdl hfixed hff hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c2x2

theorem TerminalPointRows.loss_I_Fixed9R22 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (az orderH charge : ℤ) (hH : 16 ≤ orderH)
    (ratioOrder : 4 * az = n.secondDenominator + 4 * n.terminalDenominator +
      3 * n.terminalVOrder - n.resultantDirection - n.finalSource)
    (chargeNonnegative : 0 ≤ charge) (chargeLower : n.secondNumerator - orderH ≤ charge)
    (g1ZeroOrH : n.secondNumerator ≤ 0 ∨ orderH ≤ n.secondNumerator)
    (g1HOr2H : n.secondNumerator ≤ orderH ∨ 2 * orderH ≤ n.secondNumerator)
    (ratioGap : 16 * az ≤ 5 * orderH ∨ 6 * orderH ≤ 16 * az)
    (rho dn blocks : ℤ) (hfix : orderH=512) (azFix : az=32*rho) (dFix : n.secondDenominator=512*dn) (cFix : charge=1024*blocks) (par : n.secondNumerator=charge ∨ n.secondNumerator=charge+orderH) :
    48 * (n.secondNumerator - n.firstDirection) ≤ 14 * n.determinant + 118 * n.terminalDenominator + -3 * n.finalSource + 4 * charge + (5) * n.signedCost + k.lossIBonusFixed9R22 := by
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusFixed9R22, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossIFixed9R22_exterior_int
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusFixed9R22, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossIFixed9R22_high_int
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusFixed9R22, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossIFixed9R22_exception_int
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusFixed9R22, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossIFixed9R22_three_int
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusFixed9R22, mul_one] at hsc hpe hpb ⊢
    have hgoal := lossIFixed9R22_one_int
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusFixed9R22, mul_one] at hsc hpe hpb ⊢
    have hgoal := lossIFixed9R22_zero_int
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
