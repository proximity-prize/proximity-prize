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
def TerminalSiteKind.lossIBonusTwelve6416 : TerminalSiteKind → ℤ
  | .three => 0
  | .one => 10
  | .zero => 10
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

private theorem transportLeaf0 {o g1 wp m zz e2 k loss R fw x ep : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ wp) (u4 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : fw = wp + (R - g1)) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 0) (u9 : o = 2 * e2 + zz) (u10 : x = e2 + wp) (u11 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11]

private theorem transportLeaf1 {o g1 wp m zz e2 th k loss R fw x ep : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ wp) (u3 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : ep ≤ th - m) (u6 : fw = wp + (R - g1)) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th) (u9 : m ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : x = e2 + wp) (u12 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12]

private theorem transportLeaf2 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 0 ≤ zd) (u4 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g1 = 0) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf3 {o g1 yd wp m zz e2 k loss R fw x ep : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g1) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 0) (u10 : o = 2 * e2 + zz) (u11 : wp = g1 + yd) (u12 : x = e2 + wp) (u13 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf4 {a h o g1 yd zd wp m yy zz e2 th k kr loss R fw x Vv sc ep az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g1) (u2 : 0 ≤ h) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ yd) (u6 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : 2 * ep ≤ k) (u8 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u9 : Vv = kr - 2 * x) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zd = 0) (u22 : zz = 0) : False := by
  rcases (show az ≤ (0:ℤ) ∨ (1:ℤ) ≤ az by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0]

private theorem transportLeaf5 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 0 ≤ zd) (u4 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g + zd ≤ wp) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf6 {o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : 2 * m ≤ th) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : Vv = kr - 2 * x) (u8 : fw = wp + (R - g1)) (u9 : k = 2 * kr) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  omega

private theorem transportLeaf7 {o g g1 zd wp m zz e2 th k loss R fw x ep : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u3 : 2 * ep ≤ k) (u4 : ep ≤ th - m) (u5 : fw = wp + (R - g1)) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 2 * m - th) (u8 : o = 2 * e2 + zz) (u9 : th = o + 2 * g) (u10 : th ≤ 2 * m) (u11 : wp = g + zd) (u12 : x = e2 + wp) (u13 : zz = 1) : False := by
  omega

private theorem transportLeaf8 {a h o g g1 zd wp m yy zz e2 th k kr loss R fw x Vv sc ep az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 0 ≤ zd) (u4 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : Vv = kr - 2 * x) (u8 : a + h = 2 * o + yy) (u9 : az = 256 * rho) (u10 : fw = wp + (R - g1)) (u11 : g1 = 0) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : th ≤ 2 * m) (u20 : wp = g + zd) (u21 : x = e2 + wp) (u22 : yy ≤ 1) (u23 : zz = 1) : False := by
  rcases (show rho ≤ (-1:ℤ) ∨ (0:ℤ) ≤ rho by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0]
  · rcases (show x ≤ (-1:ℤ) ∨ (0:ℤ) ≤ x by omega) with split1|split1
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1]
    · rcases (show rho ≤ (0:ℤ) ∨ (1:ℤ) ≤ rho by omega) with split2|split2
      · rcases (show wp ≤ (0:ℤ) ∨ (1:ℤ) ≤ wp by omega) with split3|split3
        · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split4|split4
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3, split4]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3, split4]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2]

private theorem transportLeaf9 {o g1 zd P wp m zz e2 k kr loss R fw x Vv sc ep az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : P = e2 + 2 * wp) (u8 : Vv = kr - 2 * x) (u9 : fw = wp + (R - g1)) (u10 : k = 2 * kr) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : x = e2 + wp) (u16 : zd = 0) (u17 : zz = 1) : False := by
  rcases (show az ≤ (-1:ℤ) ∨ (0:ℤ) ≤ az by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0]
  · rcases (show Vv ≤ (0:ℤ) ∨ (1:ℤ) ≤ Vv by omega) with split1|split1
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0, split1]
    · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split2|split2
      · rcases (show az ≤ (0:ℤ) ∨ (1:ℤ) ≤ az by omega) with split3|split3
        · rcases (show fw ≤ (0:ℤ) ∨ (1:ℤ) ≤ fw by omega) with split4|split4
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0, split1, split2, split3, split4]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0, split1, split2, split3, split4]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0, split1, split2, split3]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0, split1, split2]

private theorem transportLeaf10 {a h o g g1 yd zd wp m yy zz e2 th k kr loss R fw x Vv sc ep az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : Vv = kr - 2 * x) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = 0) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th = o + 2 * g) (u18 : th ≤ 2 * m) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zd = 0) (u23 : zz = 1) : False := by
  omega

private theorem transportLeaf11 {a h o g g1 yd zd wp m yy zz e2 th k kr loss R fw x Vv sc ep az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g1) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u8 : Vv = kr - 2 * x) (u9 : a + h = 2 * o + yy) (u10 : az = 256 * rho) (u11 : fw = wp + (R - g1)) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : th ≤ 2 * m) (u20 : wp = g1 + yd) (u21 : x = e2 + wp) (u22 : yy ≤ 1) (u23 : zd = 0) (u24 : zz = 1) : False := by
  rcases (show rho ≤ (-1:ℤ) ∨ (0:ℤ) ≤ rho by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]
  · rcases (show e2 ≤ (-1:ℤ) ∨ (0:ℤ) ≤ e2 by omega) with split1|split1
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1]
    · rcases (show g ≤ (-1:ℤ) ∨ (0:ℤ) ≤ g by omega) with split2|split2
      · rcases (show e2 ≤ (0:ℤ) ∨ (1:ℤ) ≤ e2 by omega) with split3|split3
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3]
        · rcases (show g ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ g by omega) with split4|split4
          · rcases (show e2 ≤ (1:ℤ) ∨ (2:ℤ) ≤ e2 by omega) with split5|split5
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5]
            · rcases (show g ≤ (-3:ℤ) ∨ (-2:ℤ) ≤ g by omega) with split6|split6
              · rcases (show e2 ≤ (2:ℤ) ∨ (3:ℤ) ≤ e2 by omega) with split7|split7
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7]
                · rcases (show g ≤ (-4:ℤ) ∨ (-3:ℤ) ≤ g by omega) with split8|split8
                  · rcases (show rho ≤ (0:ℤ) ∨ (1:ℤ) ≤ rho by omega) with split9|split9
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                  · rcases (show rho ≤ (0:ℤ) ∨ (1:ℤ) ≤ rho by omega) with split9|split9
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
              · rcases (show rho ≤ (0:ℤ) ∨ (1:ℤ) ≤ rho by omega) with split7|split7
                · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split8|split8
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6, split7]
          · rcases (show rho ≤ (0:ℤ) ∨ (1:ℤ) ≤ rho by omega) with split5|split5
            · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split6|split6
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5, split6]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5]
      · rcases (show rho ≤ (0:ℤ) ∨ (1:ℤ) ≤ rho by omega) with split3|split3
        · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split4|split4
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3]

private theorem transportLeaf12 {o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : 2 * m ≤ th) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : Vv = kr - 2 * x) (u8 : fw = wp + (R - g1)) (u9 : g + zd ≤ wp) (u10 : k = 2 * kr) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  omega

private theorem transportLeaf13 {o g g1 zd wp m zz e2 th k loss R fw x ep : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u3 : 2 * ep ≤ k) (u4 : ep ≤ th - m) (u5 : fw = wp + (R - g1)) (u6 : g + zd ≤ wp) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th) (u9 : o = 2 * e2 + zz) (u10 : th = o + 2 * g) (u11 : th ≤ 2 * m) (u12 : x = e2 + wp) (u13 : zz = 1) : False := by
  omega

private theorem transportLeaf14 {a h o g g1 zd wp m yy zz e2 th k kr loss R fw x Vv sc ep az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 0 ≤ zd) (u4 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : Vv = kr - 2 * x) (u8 : a + h = 2 * o + yy) (u9 : az = 256 * rho) (u10 : fw = wp + (R - g1)) (u11 : g + zd ≤ wp) (u12 : g1 = 0) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th - m - a = 2 * R) (u19 : th = o + 2 * g) (u20 : th ≤ 2 * m) (u21 : x = e2 + wp) (u22 : yy ≤ 1) (u23 : zz = 1) : False := by
  rcases (show rho ≤ (-1:ℤ) ∨ (0:ℤ) ≤ rho by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0]
  · rcases (show x ≤ (-1:ℤ) ∨ (0:ℤ) ≤ x by omega) with split1|split1
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1]
    · rcases (show rho ≤ (0:ℤ) ∨ (1:ℤ) ≤ rho by omega) with split2|split2
      · rcases (show wp ≤ (0:ℤ) ∨ (1:ℤ) ≤ wp by omega) with split3|split3
        · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split4|split4
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3, split4]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3, split4]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2]

private theorem transportLeaf15 {o g g1 zd wp m zz e2 k loss R fw x ep : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 0) (u10 : o = 2 * e2 + zz) (u11 : wp = g + zd) (u12 : x = e2 + wp) (u13 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf16 {o g g1 zd wp m zz e2 th k loss R fw x ep : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u3 : 2 * ep ≤ k) (u4 : ep ≤ th - m) (u5 : fw = wp + (R - g1)) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 2 * m - th) (u8 : m ≤ 2 * th) (u9 : o = 2 * e2 + zz) (u10 : th = o + 2 * g) (u11 : wp = g + zd) (u12 : x = e2 + wp) (u13 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf17 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb H az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u3 : 2 * ep ≤ k) (u4 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u5 : H = 4096) (u6 : P = e2 + 2 * wp) (u7 : Vv = kr - 2 * x) (u8 : az = 256 * rho) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = H) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : m ≤ 2 * th) (u16 : o = 2 * e2 + zz) (u17 : pb = 0) (u18 : sc = k + R - g1) (u19 : th - m - a = 2 * R) (u20 : th = o + 2 * g) (u21 : x = e2 + wp) (u22 : zd = 0) (u23 : zz = 0) : False := by
  omega

private theorem transportLeaf18 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb H az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 0 ≤ h) (u3 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : H = 4096) (u8 : P = e2 + 2 * wp) (u9 : Vv = kr - 2 * x) (u10 : az = 256 * rho) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = H) (u14 : k = 2 * kr) (u15 : loss = -(o + 2 * fw)) (u16 : loss ≤ 2 * m - th) (u17 : o = 2 * e2 + zz) (u18 : sc = k + R - g1) (u19 : th - m - a = 2 * R) (u20 : th = o + 2 * g) (u21 : wp = g + zd) (u22 : x = e2 + wp) (u23 : zd = 0) (u24 : zz = 0) : False := by
  rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]

private theorem transportLeaf19 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb H az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 0 ≤ h) (u3 : 0 ≤ th - ep - h) (u4 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u8 : H = 4096) (u9 : P = e2 + 2 * wp) (u10 : Vv = kr - 2 * x) (u11 : az = 256 * rho) (u12 : fw = wp + (R - g1)) (u13 : g - R - pb ≤ P) (u14 : g1 = H) (u15 : k = 2 * kr) (u16 : loss = -(o + 2 * fw)) (u17 : loss ≤ 2 * m - th) (u18 : o = 2 * e2 + zz) (u19 : sc = k + R - g1) (u20 : th - m - a = 2 * R) (u21 : th = o + 2 * g) (u22 : x = e2 + wp) (u23 : zd = 0) (u24 : zz = 0) : False := by
  rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]

private theorem transportLeaf20 {o g g1 yd zd wp m zz e2 th k loss R fw x ep H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : H = 4096) (u6 : ep ≤ th - m) (u7 : fw = wp + (R - g1)) (u8 : g1 + yd ≤ g + zd) (u9 : g1 = H) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : o = 2 * e2 + zz) (u13 : th = o + 2 * g) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) (u16 : zd = 0) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf21 {a h o g g1 yd wp m yy zz e2 th k loss R fw x ep H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : H = 4096) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g1 = H) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf22 {o g g1 zd wp m zz e2 th k loss R fw x ep : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : ep ≤ th - m) (u7 : fw = wp + (R - g1)) (u8 : g + zd ≤ wp) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : o = 2 * e2 + zz) (u12 : th = o + 2 * g) (u13 : x = e2 + wp) (u14 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf23 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : H = 4096) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf24 {g1 chg H : ℤ} (u0 : 2 * H ≤ g1) (u1 : H = 4096) (u2 : chg = 0) (u3 : g1 - H ≤ chg) : False := by
  linarith only [u0, u1, u2, u3]

private theorem transportLeaf25 {a o g1 wp zz e2 k loss R fw x sc : ℤ} (u0 : 0 ≤ a + zz + 4 * sc) (u1 : 0 ≤ o) (u2 : 0 ≤ wp) (u3 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u4 : a = 0) (u5 : fw = wp + (R - g1)) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 0) (u8 : o = 2 * e2 + zz) (u9 : sc = k + R - g1) (u10 : x = e2 + wp) (u11 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11]

private theorem transportLeaf26 {a o g1 wp m zz e2 th k loss R fw x ep : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ wp) (u3 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : a = 0) (u6 : fw = wp + (R - g1)) (u7 : g1 = 0) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : th - m - a = 2 * R) (u13 : x = e2 + wp) (u14 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf27 {a o g1 wp m zz e2 th k loss R fw x sc ep : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a + zz + 4 * sc) (u2 : 0 ≤ o) (u3 : 0 ≤ wp) (u4 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : a = 0) (u7 : fw = wp + (R - g1)) (u8 : g1 = 0) (u9 : loss = -(o + 2 * fw)) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th - m - a = 2 * R) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf28 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep H az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u3 : 2 * ep ≤ k) (u4 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u5 : H = 4096) (u6 : Vv = kr - 2 * x) (u7 : a = 0) (u8 : az = 256 * rho) (u9 : fw = wp + (R - g1)) (u10 : g1 = H) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g + zd) (u20 : x = e2 + wp) (u21 : zz = 1) : False := by
  rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, split0]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, split0]

private theorem transportLeaf29 {o g1 yd wp m zz e2 k loss R fw x ep H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : H = 4096) (u7 : fw = wp + (R - g1)) (u8 : g1 = H) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : o = 2 * e2 + zz) (u12 : wp = g1 + yd) (u13 : x = e2 + wp) (u14 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf30 {o g1 yd wp m zz e2 th k loss R fw x ep H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : H = 4096) (u7 : ep ≤ th - m) (u8 : fw = wp + (R - g1)) (u9 : g1 = H) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : o = 2 * e2 + zz) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf31 {a o g g1 yd zd wp m zz e2 th k loss R fw x ep H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : H = 4096) (u6 : a = 0) (u7 : fw = wp + (R - g1)) (u8 : g1 + yd ≤ g + zd) (u9 : g1 = H) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : zd = 0) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf32 {a o g g1 yd zd wp zz e2 k loss R fw x sc H : ℤ} (u0 : 0 ≤ a + zz + 4 * sc) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u4 : H = 4096) (u5 : a = 0) (u6 : fw = wp + (R - g1)) (u7 : g + zd = g1 + yd) (u8 : g + zd ≤ wp) (u9 : g1 = H) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf33 {o g g1 yd zd wp m zz e2 th k loss R fw x ep H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : H = 4096) (u6 : ep ≤ th - m) (u7 : fw = wp + (R - g1)) (u8 : g + zd = g1 + yd) (u9 : g + zd ≤ wp) (u10 : g1 = H) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : th = o + 2 * g) (u15 : x = e2 + wp) (u16 : zd = 0) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf34 {a o g g1 yd zd wp m zz e2 th k loss R fw x ep H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : H = 4096) (u6 : a = 0) (u7 : fw = wp + (R - g1)) (u8 : g + zd = g1 + yd) (u9 : g + zd ≤ wp) (u10 : g1 = H) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zd = 0) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf35 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ wp) (u3 : 0 ≤ zd) (u4 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g1 = 0) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf36 {a h o g1 yd zd wp m yy zz e2 th k kr loss R fw x Vv sc ep az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g1) (u2 : 0 ≤ h) (u3 : 0 ≤ m) (u4 : 0 ≤ yd) (u5 : 1 ≤ a) (u6 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u7 : 2 * ep ≤ k) (u8 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u9 : Vv = kr - 2 * x) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zd = 0) (u22 : zz = 0) : False := by
  rcases (show az ≤ (0:ℤ) ∨ (1:ℤ) ≤ az by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0]

private theorem transportLeaf37 {a h o g1 wp m yy zz e2 k loss R fw x ep : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ m) (u3 : 0 ≤ wp) (u4 : 1 ≤ a) (u5 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : o = 2 * e2 + zz) (u12 : x = e2 + wp) (u13 : yy ≤ 1) (u14 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf38 {o g g1 zd wp m zz e2 th k loss R fw x ep : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u3 : 2 * ep ≤ k) (u4 : ep ≤ th - m) (u5 : fw = wp + (R - g1)) (u6 : g + zd ≤ wp) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th) (u9 : m ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : th = o + 2 * g) (u12 : x = e2 + wp) (u13 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf39 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ wp) (u3 : 0 ≤ zd) (u4 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g + zd ≤ wp) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf40 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb H az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 1 ≤ a) (u2 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u3 : 2 * ep ≤ k) (u4 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u5 : H = 4096) (u6 : P = e2 + 2 * wp) (u7 : Vv = kr - 2 * x) (u8 : az = 256 * rho) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = H) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : sc = k + R - g1) (u18 : th - m - a = 2 * R) (u19 : th = o + 2 * g) (u20 : wp = g + zd) (u21 : x = e2 + wp) (u22 : zd = 0) (u23 : zz = 1) : False := by
  rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0]

private theorem transportLeaf41 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb H az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 1 ≤ a) (u3 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : H = 4096) (u8 : P = e2 + 2 * wp) (u9 : Vv = kr - 2 * x) (u10 : az = 256 * rho) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = H) (u14 : k = 2 * kr) (u15 : loss = -(o + 2 * fw)) (u16 : loss ≤ 2 * m - th) (u17 : o = 2 * e2 + zz) (u18 : sc = k + R - g1) (u19 : th - m - a = 2 * R) (u20 : th = o + 2 * g) (u21 : wp = g + zd) (u22 : x = e2 + wp) (u23 : zd = 0) (u24 : zz = 1) : False := by
  rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]

private theorem transportLeaf42 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb H az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ th - ep - h) (u3 : 0 ≤ zd) (u4 : 1 ≤ a) (u5 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u9 : H = 4096) (u10 : P = e2 + 2 * wp) (u11 : Vv = kr - 2 * x) (u12 : az = 256 * rho) (u13 : fw = wp + (R - g1)) (u14 : g - R - pb ≤ P) (u15 : g1 = H) (u16 : k = 2 * kr) (u17 : loss = -(o + 2 * fw)) (u18 : loss ≤ 2 * m - th) (u19 : o = 2 * e2 + zz) (u20 : sc = k + R - g1) (u21 : th - m - a = 2 * R) (u22 : th = o + 2 * g) (u23 : wp = g + zd) (u24 : x = e2 + wp) (u25 : zz = 1) : False := by
  rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0]

private theorem transportLeaf43 {a h o g1 yd wp m yy zz e2 k loss R fw x ep H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ m) (u3 : 0 ≤ yd) (u4 : 1 ≤ a) (u5 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : H = 4096) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g1 = H) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf44 {o g g1 yd zd wp m zz e2 th k loss R fw x ep H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : H = 4096) (u6 : ep ≤ th - m) (u7 : fw = wp + (R - g1)) (u8 : g1 + yd ≤ g + zd) (u9 : g1 = H) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : o = 2 * e2 + zz) (u13 : th = o + 2 * g) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) (u16 : zd = 0) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf45 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : H = 4096) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g1 + yd ≤ g + zd) (u10 : g1 = H) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zd = 0) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf46 {a h o g g1 yd zd wp m yy zz e2 k loss R fw x ep H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ m) (u3 : 0 ≤ yd) (u4 : 1 ≤ a) (u5 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : H = 4096) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 0) (u15 : o = 2 * e2 + zz) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf47 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ yd) (u3 : 1 ≤ a) (u4 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : H = 4096) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zd = 0) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf48 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : H = 4096) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g + zd = g1 + yd) (u10 : g + zd ≤ wp) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zd = 0) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf49 {a o g g1 zd wp m zz e2 th k loss R fw x sc : ℤ} (u0 : 0 ≤ m) (u1 : 0 ≤ zd) (u2 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : a = 1) (u5 : fw = wp + (R - g1)) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 0) (u8 : m + 4 ≤ 2 * th) (u9 : o = 2 * e2 + zz) (u10 : sc = k + R - g1) (u11 : th = o + 2 * g) (u12 : wp = g + zd) (u13 : x = e2 + wp) (u14 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf50 {a o g g1 zd wp m zz e2 th k loss R fw x sc ep : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : a = 1) (u6 : ep ≤ a + 2 * R) (u7 : fw = wp + (R - g1)) (u8 : g1 = 0) (u9 : loss = -(o + 2 * fw)) (u10 : m + 4 ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf51 {a o g g1 zd wp m zz e2 th k loss R fw x sc : ℤ} (u0 : 0 ≤ g) (u1 : 0 ≤ o) (u2 : 0 ≤ zd) (u3 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : a = 1) (u6 : fw = wp + (R - g1)) (u7 : g1 = 0) (u8 : loss = -(o + 2 * fw)) (u9 : m + 4 ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th - m - a = 2 * R) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf52 {o g1 wp m zz e2 th k loss R fw x ep : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ wp) (u3 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : ep ≤ th - m) (u6 : fw = wp + (R - g1)) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th) (u9 : m + 4 ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : x = e2 + wp) (u12 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12]

private theorem transportLeaf53 {a o g1 wp m zz e2 th k loss R fw x sc ep : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ wp) (u3 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 2 * ep ≤ k) (u6 : a = 1) (u7 : fw = wp + (R - g1)) (u8 : g1 = 0) (u9 : loss = -(o + 2 * fw)) (u10 : m + 4 ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th - m - a = 2 * R) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf54 {a o g g1 zd wp m zz e2 th k loss R fw x ep : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u3 : 2 * ep ≤ k) (u4 : a = 1) (u5 : fw = wp + (R - g1)) (u6 : g + zd ≤ wp) (u7 : g1 = 0) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th) (u10 : m + 4 ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : th - m - a = 2 * R) (u13 : th = o + 2 * g) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf55 {a o g1 P wp zz e2 k loss R fw x sc : ℤ} (u0 : 0 ≤ P) (u1 : 0 ≤ o) (u2 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : P = e2 + 2 * wp) (u5 : a = 1) (u6 : fw = wp + (R - g1)) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 0) (u9 : o = 2 * e2 + zz) (u10 : sc = k + R - g1) (u11 : x = e2 + wp) (u12 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12]

private theorem transportLeaf56 {o g g1 zd wp m zz e2 th k loss R fw x ep : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u3 : 2 * ep ≤ k) (u4 : ep ≤ th - m) (u5 : fw = wp + (R - g1)) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 2 * m - th) (u8 : m + 4 ≤ 2 * th) (u9 : o = 2 * e2 + zz) (u10 : th = o + 2 * g) (u11 : wp = g + zd) (u12 : x = e2 + wp) (u13 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf57 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc H az rho : ℤ} (u0 : 0 ≤ zd) (u1 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u2 : 18 ≤ a + zz + 4 * sc) (u3 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u4 : H = 4096) (u5 : Vv = kr - 2 * x) (u6 : a = 1) (u7 : az = 256 * rho) (u8 : fw = wp + (R - g1)) (u9 : g1 = H) (u10 : k = 2 * kr) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : m + 4 ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : zz = 1) : False := by
  rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0]

private theorem transportLeaf58 {o g g1 yd wp m zz e2 th k loss R fw x ep H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : H = 4096) (u7 : ep ≤ th - m) (u8 : fw = wp + (R - g1)) (u9 : g1 = H) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : o = 2 * e2 + zz) (u13 : th = o + 2 * g) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf59 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ yd) (u2 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u3 : 2 * ep ≤ k) (u4 : 2 ≤ h) (u5 : H = 4096) (u6 : a + h = 2 * o + yy) (u7 : a = 1) (u8 : fw = wp + (R - g1)) (u9 : g1 + yd ≤ g + zd) (u10 : g1 = H) (u11 : loss = -(o + 2 * fw)) (u12 : m + 4 ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zd = 0) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf60 {a h o g1 P wp yy zz e2 k loss R fw x sc : ℤ} (u0 : 0 ≤ P) (u1 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u2 : 18 ≤ a + zz + 4 * sc) (u3 : 2 ≤ h) (u4 : P = e2 + 2 * wp) (u5 : a + h = 2 * o + yy) (u6 : a = 1) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 0) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : x = e2 + wp) (u13 : yy ≤ 1) (u14 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf61 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc ep H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ yd) (u2 : 0 ≤ zd) (u3 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 2 ≤ h) (u6 : H = 4096) (u7 : a + h = 2 * o + yy) (u8 : a = 1) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf62 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc H : ℤ} (u0 : 0 ≤ o) (u1 : 0 ≤ yd) (u2 : 0 ≤ zd) (u3 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R)) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 2 ≤ h) (u6 : H = 4096) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g + zd = g1 + yd) (u10 : g + zd ≤ wp) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : m + 4 ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf63 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ g) (u3 : 0 ≤ m) (u4 : 0 ≤ zd) (u5 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R)) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf64 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ wp) (u3 : 0 ≤ zd) (u4 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : a + h = 2 * o + yy) (u7 : ep - 1 ≤ a + 2 * R) (u8 : fw = wp + (R - g1)) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th + 2) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf65 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ wp) (u3 : 0 ≤ zd) (u4 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g1 = 0) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th + 2) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th - m - 1 - a = 2 * R) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf66 {a h o g1 P wp yy zz e2 k loss R fw x sc : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R)) (u5 : P = e2 + 2 * wp) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : x = e2 + wp) (u13 : yy ≤ 1) (u14 : zz = 0) : False := by
  omega

private theorem transportLeaf67 {a h o g1 P wp m yy zz e2 th k loss R fw x ep : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R)) (u4 : 2 * ep - 2 ≤ k) (u5 : P = e2 + 2 * wp) (u6 : a + h = 2 * o + yy) (u7 : ep - 1 ≤ a + 2 * R) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th + 2) (u13 : o = 2 * e2 + zz) (u14 : th ≤ 2 * m) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 0) : False := by
  omega

private theorem transportLeaf68 {a h o g1 yd zd wp m yy zz e2 th k kr loss R fw x Vv sc ep az : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ g1) (u4 : 0 ≤ m) (u5 : 0 ≤ yd) (u6 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R)) (u7 : 2 * ep - 2 ≤ k) (u8 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u9 : Vv = kr - 2 * x) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - 1 - a = 2 * R) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zd = 0) (u22 : zz = 0) : False := by
  rcases (show g1 ≤ (0:ℤ) ∨ (1:ℤ) ≤ g1 by omega) with split0|split0
  · rcases (show e2 ≤ (-1:ℤ) ∨ (0:ℤ) ≤ e2 by omega) with split1|split1
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1]
    · rcases (show az ≤ (0:ℤ) ∨ (1:ℤ) ≤ az by omega) with split2|split2
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1, split2]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0]

private theorem transportLeaf69 {o g g1 zd wp m zz e2 th k loss R fw x ep : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R)) (u4 : 2 * ep - 2 ≤ k) (u5 : fw = wp + (R - g1)) (u6 : g + zd ≤ wp) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2) (u9 : m ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : th = o + 2 * g) (u12 : x = e2 + wp) (u13 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf70 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ wp) (u3 : 0 ≤ zd) (u4 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : a + h = 2 * o + yy) (u7 : ep - 1 ≤ a + 2 * R) (u8 : fw = wp + (R - g1)) (u9 : g + zd ≤ wp) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th + 2) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf71 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ wp) (u3 : 0 ≤ zd) (u4 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g + zd ≤ wp) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th + 2) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - 1 - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf72 {o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R)) (u4 : 2 * ep - 2 ≤ k) (u5 : 2 * m ≤ th) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : Vv = kr - 2 * x) (u8 : fw = wp + (R - g1)) (u9 : k = 2 * kr) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  omega

private theorem transportLeaf73 {o g g1 zd wp m zz e2 th k loss R fw x ep : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R)) (u3 : 2 * ep - 2 ≤ k) (u4 : ep ≤ th - m) (u5 : fw = wp + (R - g1)) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 2 * m - th + 2) (u8 : o = 2 * e2 + zz) (u9 : th = o + 2 * g) (u10 : th ≤ 2 * m) (u11 : wp = g + zd) (u12 : x = e2 + wp) (u13 : zz = 1) : False := by
  omega

private theorem transportLeaf74 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb H az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R)) (u3 : 2 * ep - 2 ≤ k) (u4 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u5 : H = 4096) (u6 : P = e2 + 2 * wp) (u7 : Vv = kr - 2 * x) (u8 : az = 256 * rho) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 = H) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : sc = k + R - g1) (u18 : th - m - 1 - a = 2 * R) (u19 : th = o + 2 * g) (u20 : wp = g + zd) (u21 : x = e2 + wp) (u22 : zd = 0) (u23 : zz = 1) : False := by
  rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0]

private theorem transportLeaf75 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb H az rho : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ a) (u4 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 0) (u7 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u8 : H = 4096) (u9 : P = e2 + 2 * wp) (u10 : Vv = kr - 2 * x) (u11 : az = 256 * rho) (u12 : fw = wp + (R - g1)) (u13 : g - 1 - R - pb ≤ P) (u14 : g1 = H) (u15 : k = 2 * kr) (u16 : loss = -(o + 2 * fw)) (u17 : loss ≤ 2 * m - th + 2) (u18 : o = 2 * e2 + zz) (u19 : sc = k + R - g1) (u20 : th - m - 1 - a = 2 * R) (u21 : th = o + 2 * g) (u22 : x = e2 + wp) (u23 : zd = 0) (u24 : zz = 1) : False := by
  rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]

private theorem transportLeaf76 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb H az rho : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ a) (u4 : 0 ≤ zd) (u5 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * pb - (th - ep - h - 1) = 1) (u7 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u8 : H = 4096) (u9 : P = e2 + 2 * wp) (u10 : Vv = kr - 2 * x) (u11 : az = 256 * rho) (u12 : fw = wp + (R - g1)) (u13 : g - 1 - R - pb ≤ P) (u14 : g1 = H) (u15 : k = 2 * kr) (u16 : loss = -(o + 2 * fw)) (u17 : loss ≤ 2 * m - th + 2) (u18 : m ≤ 2 * th) (u19 : o = 2 * e2 + zz) (u20 : sc = k + R - g1) (u21 : th - m - 1 - a = 2 * R) (u22 : th = o + 2 * g) (u23 : wp = g + zd) (u24 : x = e2 + wp) (u25 : zz = 1) : False := by
  rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0]

private theorem transportLeaf77 {a h o g1 yd wp yy zz e2 k loss R fw x sc H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : -10 ≤ a + zz + 4 * sc) (u3 : 0 ≤ yd) (u4 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R)) (u5 : H = 4096) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g1 = H) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : yy ≤ 1) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf78 {a h o g1 yd wp m yy zz e2 th k loss R fw x sc ep H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : -10 ≤ a + zz + 4 * sc) (u3 : 0 ≤ 2 * ep - m) (u4 : 0 ≤ yd) (u5 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep - 2 ≤ k) (u7 : H = 4096) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf79 {a h o g1 yd wp m yy zz e2 th k loss R fw x sc ep H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : -10 ≤ a + zz + 4 * sc) (u3 : 0 ≤ 2 * ep - m) (u4 : 0 ≤ yd) (u5 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep - 2 ≤ k) (u7 : H = 4096) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g1 = H) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - 1 - a = 2 * R) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf80 {o g g1 yd zd wp m zz e2 k loss R fw x ep H : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ m) (u3 : 0 ≤ yd) (u4 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : H = 4096) (u7 : fw = wp + (R - g1)) (u8 : g + zd = g1 + yd) (u9 : g + zd ≤ wp) (u10 : g1 = H) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2) (u13 : o = 2 * e2 + zz) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf81 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc ep H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : -10 ≤ a + zz + 4 * sc) (u3 : 0 ≤ 2 * ep - m) (u4 : 0 ≤ yd) (u5 : 0 ≤ zd) (u6 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R)) (u7 : H = 4096) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th + 2) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf82 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : H = 4096) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g + zd = g1 + yd) (u10 : g + zd ≤ wp) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th - m - 1 - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zd = 0) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf83 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc : ℤ} (u0 : -1 ≤ h) (u1 : -11 ≤ a + zz + 4 * sc) (u2 : 0 ≤ g) (u3 : 0 ≤ m) (u4 : 0 ≤ zd) (u5 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R)) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf84 {o g g1 zd wp m zz e2 th k loss R fw x ep : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R)) (u3 : 2 * ep - 2 ≤ k) (u4 : ep ≤ th - m) (u5 : fw = wp + (R - g1)) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 2 * m - th + 2) (u8 : m ≤ 2 * th) (u9 : o = 2 * e2 + zz) (u10 : th = o + 2 * g) (u11 : wp = g + zd) (u12 : x = e2 + wp) (u13 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf85 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ g) (u3 : 0 ≤ zd) (u4 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g1 = 0) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th + 2) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th - m - 1 - a = 2 * R) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf86 {a h o g1 P wp m yy zz e2 k loss R fw x ep : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ m) (u5 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep - 2 ≤ k) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2) (u12 : o = 2 * e2 + zz) (u13 : x = e2 + wp) (u14 : yy ≤ 1) (u15 : zz = 0) : False := by
  omega

private theorem transportLeaf87 {a h o g1 P wp m yy zz e2 th k loss R fw x ep : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ m) (u4 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : ep - 1 ≤ a + 2 * R) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : o = 2 * e2 + zz) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 0) : False := by
  omega

private theorem transportLeaf88 {o g g1 zd wp m zz e2 th k loss R fw x ep : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R)) (u3 : 2 * ep - 2 ≤ k) (u4 : ep ≤ th - m) (u5 : fw = wp + (R - g1)) (u6 : g + zd ≤ wp) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th + 2) (u9 : m ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : th = o + 2 * g) (u12 : x = e2 + wp) (u13 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf89 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb H az rho : ℤ} (u0 : -1 ≤ h) (u1 : -11 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ a) (u4 : 0 ≤ zd) (u5 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * pb - (th - ep - h - 1) = 0) (u7 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u8 : H = 4096) (u9 : P = e2 + 2 * wp) (u10 : Vv = kr - 2 * x) (u11 : az = 256 * rho) (u12 : fw = wp + (R - g1)) (u13 : g - 1 - R - pb ≤ P) (u14 : g1 = H) (u15 : k = 2 * kr) (u16 : loss = -(o + 2 * fw)) (u17 : loss ≤ 2 * m - th + 2) (u18 : m ≤ 2 * th) (u19 : o = 2 * e2 + zz) (u20 : sc = k + R - g1) (u21 : th - m - 1 - a = 2 * R) (u22 : th = o + 2 * g) (u23 : wp = g + zd) (u24 : x = e2 + wp) (u25 : zz = 1) : False := by
  rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0]

private theorem transportLeaf90 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb H az rho : ℤ} (u0 : -1 ≤ h) (u1 : -11 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ a) (u4 : 0 ≤ zd) (u5 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * pb - (th - ep - h - 1) = 1) (u7 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u8 : H = 4096) (u9 : P = e2 + 2 * wp) (u10 : Vv = kr - 2 * x) (u11 : az = 256 * rho) (u12 : fw = wp + (R - g1)) (u13 : g - 1 - R - pb ≤ P) (u14 : g1 = H) (u15 : k = 2 * kr) (u16 : loss = -(o + 2 * fw)) (u17 : loss ≤ 2 * m - th + 2) (u18 : m ≤ 2 * th) (u19 : o = 2 * e2 + zz) (u20 : sc = k + R - g1) (u21 : th - m - 1 - a = 2 * R) (u22 : th = o + 2 * g) (u23 : wp = g + zd) (u24 : x = e2 + wp) (u25 : zz = 1) : False := by
  rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0]

private theorem transportLeaf91 {a h o g1 yd wp yy zz e2 k loss R fw x sc H : ℤ} (u0 : -1 ≤ h) (u1 : -11 ≤ a + zz + 4 * sc) (u2 : 0 ≤ a) (u3 : 0 ≤ yd) (u4 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R)) (u5 : H = 4096) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g1 = H) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : yy ≤ 1) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf92 {a h o g1 yd wp m yy zz e2 th k loss R fw x sc ep H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : -11 ≤ a + zz + 4 * sc) (u3 : 0 ≤ 2 * ep - m) (u4 : 0 ≤ yd) (u5 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep - 2 ≤ k) (u7 : H = 4096) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf93 {a h o g1 yd wp m yy zz e2 th k loss R fw x sc ep H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : -11 ≤ a + zz + 4 * sc) (u3 : 0 ≤ 2 * ep - m) (u4 : 0 ≤ yd) (u5 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R)) (u6 : 2 * ep - 2 ≤ k) (u7 : H = 4096) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g1 = H) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - 1 - a = 2 * R) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf94 {a h o g g1 yd zd wp yy zz e2 k loss R fw x sc H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : -11 ≤ a + zz + 4 * sc) (u3 : 0 ≤ yd) (u4 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R)) (u5 : H = 4096) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g + zd = g1 + yd) (u9 : g + zd ≤ wp) (u10 : g1 = H) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf95 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc ep H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : -11 ≤ a + zz + 4 * sc) (u3 : 0 ≤ 2 * ep - m) (u4 : 0 ≤ yd) (u5 : 0 ≤ zd) (u6 : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R)) (u7 : H = 4096) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th + 2) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem lossITwelve6416_exterior_int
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
    (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 0 ∧ zz = 1) ∨ (g1 = H ∧ zd = 0 ∧ zz = 0) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 0)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) (rho : ℤ) (hfixed : H = 4096) (haz : az = 256 * rho) (hdenZero : zd = 0) (hchZero : chg = 0) :
    24 * (g1 - R) ≤ 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) := by
  by_contra! bad
  have badI : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩ | ⟨hg1c3x0,hg1c3x1,hg1c3x2⟩
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf0 hep0 hm ho hwp badI hdl hpeq hloss hsc0x1 hsf hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf1 hep0 ho hwp badI hdl hpe0x0 hpeq hloss hsc1x1 hmcap hsf hDeq hg1c0x1
        · exact transportLeaf2 hep0 hg hh hzd badI hdl hff hpeq hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf3 hep0 hg1_0 hm ho hyd badI hdl hpeq hloss hsc0x1 hsf hcr1x0 hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf1 hep0 ho hwp badI hdl hpe0x0 hpeq hloss hsc1x1 hmcap hsf hDeq hg1c0x1
        · exact transportLeaf4 hep0 hg1_0 hh hm ho hyd badI hdl hratio hVeq hff hpeq hdeq hloss hmcap hsf hSeq hpe1x0 hcr1x0 hDeq hyy1 hdenZero hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf0 hep0 hm ho hwp badI hdl hpeq hloss hsc0x1 hsf hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf1 hep0 ho hwp badI hdl hpe0x0 hpeq hloss hsc1x1 hmcap hsf hDeq hg1c0x1
        · exact transportLeaf5 hep0 hg hh hzd badI hdl hff hpeq hcr2x1 hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf6 hep0 hm hzd badI hdl hsc0x0 hratio hVeq hpeq hdeq hloss hsc0x1 hsf hSeq hwr hcr0x0 hDeq hg1c1x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf7 hep0 hzd badI hdl hpe0x0 hpeq hloss hsc1x1 hsf hwr hsc1x0 hcr0x0 hDeq hg1c1x1
        · exact transportLeaf8 hep0 hg hh hzd badI hdl hratio hVeq hff haz hpeq hg1c1x0 hdeq hloss hmcap hsf hSeq hpe1x0 hwr hsc1x0 hcr0x0 hDeq hyy1 hg1c1x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf9 hep0 hP hm ho badI hdl hratio hcf hVeq hpeq hdeq hloss hsc0x1 hsf hSeq hDeq hdenZero hg1c1x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf10 hep0 hh ho hyd badI hdl hratio hVeq hff hpe0x1 hpe0x0 hpeq hg1c1x0 hdeq hloss hsf hSeq hwr hsc1x0 hcr1x0 hDeq hyy1 hdenZero hg1c1x1
        · exact transportLeaf11 hep0 hg1_0 hh ho hyd badI hdl hratio hVeq hff haz hpeq hdeq hloss hmcap hsf hSeq hpe1x0 hwr hsc1x0 hcr1x0 hDeq hyy1 hdenZero hg1c1x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf12 hep0 hm hzd badI hdl hsc0x0 hratio hVeq hpeq hcr2x1 hdeq hloss hsc0x1 hsf hSeq hwr hDeq hg1c1x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf13 hep0 hzd badI hdl hpe0x0 hpeq hcr2x1 hloss hsc1x1 hsf hwr hsc1x0 hDeq hg1c1x1
        · exact transportLeaf14 hep0 hg hh hzd badI hdl hratio hVeq hff haz hpeq hcr2x1 hg1c1x0 hdeq hloss hmcap hsf hSeq hpe1x0 hwr hsc1x0 hDeq hyy1 hg1c1x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf15 hep0 hg hm ho hzd badI hdl hpeq hloss hsc0x1 hsf hcr0x0 hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf16 hep0 hzd badI hdl hpe0x0 hpeq hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf17 hep0 ha badI hdl hratio hfixed hcf hVeq haz hpeq hmp hg1c2x0 hdeq hloss hsc1x1 hmcap hsf hpb0x1 hSeq hpe1x0 hwr hDeq hdenZero hg1c2x2
          · exact transportLeaf18 hep0 ha hh badI hdl hpb1x1 hratio hfixed hcf hVeq haz hpeq hmp hg1c2x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hdenZero hg1c2x2
          · exact transportLeaf19 hep0 ha hh hpb2x0 badI hdl hpb2x1 hratio hfixed hcf hVeq haz hpeq hmp hg1c2x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hDeq hdenZero hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf0 hep0 hm ho hwp badI hdl hpeq hloss hsc0x1 hsf hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf20 hep0 ho hyd badI hdl hfixed hpe0x0 hpeq hcr1x1 hg1c2x0 hloss hsc1x1 hsf hwr hcr1x0 hDeq hdenZero hg1c2x2
        · exact transportLeaf21 hep0 hg hh ho hyd badI hdl hfixed hff hpeq hg1c2x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf0 hep0 hm ho hwp badI hdl hpeq hloss hsc0x1 hsf hDeq hg1c2x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf22 hep0 hg ho hzd badI hdl hpe0x0 hpeq hcr2x1 hloss hsc1x1 hsf hwr hDeq hg1c2x2
        · exact transportLeaf23 hep0 hg hh ho hyd badI hdl hfixed hff hpeq hcr2x0 hcr2x1 hg1c2x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c2x2
  · exact transportLeaf24 hg1c3x0 hfixed hchZero hchgLo

private theorem lossITwelve6416_high_int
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
    (hres : 0 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) (rho : ℤ) (hfixed : H = 4096) (haz : az = 256 * rho) (hdenZero : zd = 0) (hchZero : chg = 0) :
    24 * (g1 - R) ≤ 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) := by
  by_contra! bad
  have badI : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf25 hres ho hwp badI ha hpeq hloss hsc0x1 hsf hSeq hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf1 hep0 ho hwp badI hdl hpe0x0 hpeq hloss hsc1x1 hmcap hsf hDeq hg1c0x1
        · exact transportLeaf26 hep0 ho hwp badI hdl ha hpeq hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hDeq hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf25 hres ho hwp badI ha hpeq hloss hsc0x1 hsf hSeq hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf1 hep0 ho hwp badI hdl hpe0x0 hpeq hloss hsc1x1 hmcap hsf hDeq hg1c0x1
        · exact transportLeaf27 hep0 hres ho hwp badI hdl ha hpeq hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hDeq hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf25 hres ho hwp badI ha hpeq hloss hsc0x1 hsf hSeq hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf1 hep0 ho hwp badI hdl hpe0x0 hpeq hloss hsc1x1 hmcap hsf hDeq hg1c0x1
        · exact transportLeaf27 hep0 hres ho hwp badI hdl ha hpeq hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hDeq hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf6 hep0 hm hzd badI hdl hsc0x0 hratio hVeq hpeq hdeq hloss hsc0x1 hsf hSeq hwr hcr0x0 hDeq hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf7 hep0 hzd badI hdl hpe0x0 hpeq hloss hsc1x1 hsf hwr hsc1x0 hcr0x0 hDeq hg1c1x2
        · exact transportLeaf28 hep0 hzd badI hdl hratio hfixed hVeq ha haz hpeq hg1c1x0 hdeq hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf29 hep0 hm ho hyd badI hdl hfixed hpeq hg1c1x0 hloss hsc0x1 hsf hcr1x0 hDeq hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf30 hep0 hm ho hyd badI hdl hfixed hpe0x0 hpeq hg1c1x0 hloss hsc1x1 hsf hcr1x0 hDeq hg1c1x2
        · exact transportLeaf31 hep0 ho hyd badI hdl hfixed ha hpeq hcr1x1 hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hdenZero hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf32 hres ho hyd badI hfixed ha hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hsc0x1 hsf hSeq hDeq hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf33 hep0 ho hyd badI hdl hfixed hpe0x0 hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hsc1x1 hsf hwr hDeq hdenZero hg1c1x2
        · exact transportLeaf34 hep0 ho hyd badI hdl hfixed ha hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hmcap hsf hpe1x0 hwr hDeq hdenZero hg1c1x2
  · exact transportLeaf24 hg1c2x0 hfixed hchZero hchgLo

private theorem lossITwelve6416_exception_int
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
    (hres : 0 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) (rho : ℤ) (hfixed : H = 4096) (haz : az = 256 * rho) (hdenZero : zd = 0) (hchZero : chg = 0) :
    24 * (g1 - R) ≤ 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) := by
  by_contra! bad
  have badI : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf0 hep0 hm ho hwp badI hdl hpeq hloss hsc0x1 hsf hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf1 hep0 ho hwp badI hdl hpe0x0 hpeq hloss hsc1x1 hmcap hsf hDeq hg1c0x1
        · exact transportLeaf35 hep0 hh hwp hzd badI hdl hff hpeq hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf0 hep0 hm ho hwp badI hdl hpeq hloss hsc0x1 hsf hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf1 hep0 ho hwp badI hdl hpe0x0 hpeq hloss hsc1x1 hmcap hsf hDeq hg1c0x1
        · exact transportLeaf36 hep0 hg1_0 hh hm hyd ha badI hdl hratio hVeq hff hpeq hdeq hloss hmcap hsf hSeq hpe1x0 hcr1x0 hDeq hyy1 hdenZero hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf37 hep0 hh hm hwp ha badI hdl hff hpeq hloss hsc0x1 hsf hDeq hyy1 hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf38 hep0 hzd badI hdl hpe0x0 hpeq hcr2x1 hloss hsc1x1 hmcap hsf hwr hDeq hg1c0x1
        · exact transportLeaf39 hep0 hh hwp hzd badI hdl hff hpeq hcr2x1 hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf6 hep0 hm hzd badI hdl hsc0x0 hratio hVeq hpeq hdeq hloss hsc0x1 hsf hSeq hwr hcr0x0 hDeq hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf7 hep0 hzd badI hdl hpe0x0 hpeq hloss hsc1x1 hsf hwr hsc1x0 hcr0x0 hDeq hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf40 hep0 ha badI hdl hratio hfixed hcf hVeq haz hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq hdenZero hg1c1x2
          · exact transportLeaf41 hep0 hh ha badI hdl hpb1x1 hratio hfixed hcf hVeq haz hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hdenZero hg1c1x2
          · exact transportLeaf42 hep0 hh hpb2x0 hzd ha badI hdl hpb2x1 hratio hfixed hcf hVeq haz hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf43 hep0 hh hm hyd ha badI hdl hfixed hff hpeq hg1c1x0 hloss hsc0x1 hsf hcr1x0 hDeq hyy1 hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf44 hep0 ho hyd badI hdl hfixed hpe0x0 hpeq hcr1x1 hg1c1x0 hloss hsc1x1 hsf hwr hcr1x0 hDeq hdenZero hg1c1x2
        · exact transportLeaf45 hep0 hh ho hyd badI hdl hfixed hff hpeq hcr1x1 hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hdenZero hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf46 hep0 hh hm hyd ha badI hdl hfixed hff hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hsc0x1 hsf hDeq hyy1 hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf47 hep0 hh hyd ha badI hdl hfixed hff hpe0x0 hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hsc1x1 hsf hwr hDeq hyy1 hdenZero hg1c1x2
        · exact transportLeaf48 hep0 hh ho hyd badI hdl hfixed hff hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hdenZero hg1c1x2
  · exact transportLeaf24 hg1c2x0 hfixed hchZero hchgLo

private theorem lossITwelve6416_three_int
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
    (hres : 18 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) (rho : ℤ) (hfixed : H = 4096) (haz : az = 256 * rho) (hdenZero : zd = 0) (hchZero : chg = 0) :
    24 * (g1 - R) ≤ 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) := by
  by_contra! bad
  have badI : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (0) + 1 ≤ 24 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf49 hm hzd badI hres ha hpeq hloss hsc0x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf50 hep0 hm hzd badI hres ha hpe0x1 hpeq hg1c0x0 hloss hmcap hsf hSeq hwr hcr0x0 hDeq hg1c0x1
        · exact transportLeaf51 hg ho hzd badI hres ha hpeq hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf0 hep0 hm ho hwp badI hdl hpeq hloss hsc0x1 hsf hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf52 hep0 ho hwp badI hdl hpe0x0 hpeq hloss hsc1x1 hmcap hsf hDeq hg1c0x1
        · exact transportLeaf53 hep0 ho hwp badI hres hdl ha hpeq hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hDeq hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf0 hep0 hm ho hwp badI hdl hpeq hloss hsc0x1 hsf hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf52 hep0 ho hwp badI hdl hpe0x0 hpeq hloss hsc1x1 hmcap hsf hDeq hg1c0x1
        · exact transportLeaf54 hep0 hzd badI hdl ha hpeq hcr2x1 hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf55 hP ho badI hres hcf ha hpeq hloss hsc0x1 hsf hSeq hDeq hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf56 hep0 hzd badI hdl hpe0x0 hpeq hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c1x2
        · exact transportLeaf57 hzd badI hres hratio hfixed hVeq ha haz hpeq hg1c1x0 hdeq hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf29 hep0 hm ho hyd badI hdl hfixed hpeq hg1c1x0 hloss hsc0x1 hsf hcr1x0 hDeq hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf58 hep0 hg ho hyd badI hdl hfixed hpe0x0 hpeq hg1c1x0 hloss hsc1x1 hsf hwr hcr1x0 hDeq hg1c1x2
        · exact transportLeaf59 hep0 hyd badI hdl hh hfixed hff ha hpeq hcr1x1 hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hdenZero hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf60 hP badI hres hh hcf hff ha hpeq hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf61 hep0 hyd hzd badI hres hh hfixed hff ha hpe0x0 hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hsc1x1 hsf hSeq hwr hDeq hyy1 hg1c1x2
        · exact transportLeaf62 ho hyd hzd badI hres hh hfixed hff hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c1x2
  · exact transportLeaf24 hg1c2x0 hfixed hchZero hchgLo

private theorem lossITwelve6416_one_int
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
    (hres : -10 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) (rho : ℤ) (hfixed : H = 4096) (haz : az = 256 * rho) (hdenZero : zd = 0) (hchZero : chg = 0) :
    24 * (g1 - R) ≤ 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) := by
  by_contra! bad
  have badI : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf63 hh hres hg hm hzd badI hff hpeq hloss hsc0x1 hmcap hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf64 hh hep0 hwp hzd badI hdl hff hpe0x1 hpeq hg1c0x0 hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hyy1 hg1c0x1
        · exact transportLeaf65 hh hep0 hwp hzd badI hdl hff hpeq hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf66 hh hres hP ha badI hcf hff hpeq hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf67 hh hep0 hP badI hdl hcf hff hpe0x1 hpe0x0 hpeq hg1c0x0 hloss hsc1x1 hsf hsc1x0 hDeq hyy1 hg1c0x1
        · exact transportLeaf68 hh hep0 ha hg1_0 hm hyd badI hdl hratio hVeq hff hpeq hdeq hloss hmcap hsf hSeq hpe1x0 hcr1x0 hDeq hyy1 hdenZero hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf69 hep0 hm hzd badI hdl hpeq hcr2x1 hloss hsc0x1 hmcap hsf hwr hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf70 hh hep0 hwp hzd badI hdl hff hpe0x1 hpeq hcr2x1 hg1c0x0 hloss hsc1x1 hmcap hsf hwr hDeq hyy1 hg1c0x1
        · exact transportLeaf71 hh hep0 hwp hzd badI hdl hff hpeq hcr2x1 hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf72 hep0 hm hzd badI hdl hsc0x0 hratio hVeq hpeq hdeq hloss hsc0x1 hsf hSeq hwr hcr0x0 hDeq hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf73 hep0 hzd badI hdl hpe0x0 hpeq hloss hsc1x1 hsf hwr hsc1x0 hcr0x0 hDeq hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf74 hep0 ha badI hdl hratio hfixed hcf hVeq haz hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq hdenZero hg1c1x2
          · exact transportLeaf75 hh hres hep0 ha badI hdl hpb1x1 hratio hfixed hcf hVeq haz hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hDeq hdenZero hg1c1x2
          · exact transportLeaf76 hh hres hep0 ha hzd badI hpb2x1 hratio hfixed hcf hVeq haz hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf77 hh ho hres hyd badI hfixed hff hpeq hg1c1x0 hloss hsc0x1 hsf hSeq hcr1x0 hDeq hyy1 hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf78 hh ho hres hep0 hyd badI hdl hfixed hff hpe0x0 hpeq hg1c1x0 hloss hsc1x1 hsf hSeq hcr1x0 hDeq hyy1 hg1c1x2
        · exact transportLeaf79 hh ho hres hep0 hyd badI hdl hfixed hff hpeq hg1c1x0 hloss hmcap hsf hSeq hpe1x0 hcr1x0 hDeq hyy1 hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf80 ho hep0 hm hyd badI hdl hfixed hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hsc0x1 hsf hDeq hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf81 hh ho hres hep0 hyd hzd badI hfixed hff hpe0x0 hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hsc1x1 hsf hSeq hwr hDeq hyy1 hg1c1x2
        · exact transportLeaf82 hh ho hep0 hyd badI hdl hfixed hff hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hdenZero hg1c1x2
  · exact transportLeaf24 hg1c2x0 hfixed hchZero hchgLo

private theorem lossITwelve6416_zero_int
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
    (hres : -11 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) (rho : ℤ) (hfixed : H = 4096) (haz : az = 256 * rho) (hdenZero : zd = 0) (hchZero : chg = 0) :
    24 * (g1 - R) ≤ 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) := by
  by_contra! bad
  have badI : 11 * k + 33 * x + 5 * zz + 9 * (loss - k) + (10) + 1 ≤ 24 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf83 hh hres hg hm hzd badI hff hpeq hloss hsc0x1 hmcap hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf84 hep0 hzd badI hdl hpe0x0 hpeq hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c0x1
        · exact transportLeaf85 hh hep0 hg hzd badI hdl hff hpeq hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf86 hh hep0 hP ha hm badI hdl hcf hff hpeq hloss hsc0x1 hsf hDeq hyy1 hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf87 hh hep0 hP hm badI hdl hcf hff hpe0x1 hpe0x0 hpeq hg1c0x0 hloss hsc1x1 hsf hDeq hyy1 hg1c0x1
        · exact transportLeaf68 hh hep0 ha hg1_0 hm hyd badI hdl hratio hVeq hff hpeq hdeq hloss hmcap hsf hSeq hpe1x0 hcr1x0 hDeq hyy1 hdenZero hg1c0x1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf69 hep0 hm hzd badI hdl hpeq hcr2x1 hloss hsc0x1 hmcap hsf hwr hDeq hg1c0x1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf88 hep0 hzd badI hdl hpe0x0 hpeq hcr2x1 hloss hsc1x1 hmcap hsf hwr hDeq hg1c0x1
        · exact transportLeaf71 hh hep0 hwp hzd badI hdl hff hpeq hcr2x1 hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf72 hep0 hm hzd badI hdl hsc0x0 hratio hVeq hpeq hdeq hloss hsc0x1 hsf hSeq hwr hcr0x0 hDeq hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf73 hep0 hzd badI hdl hpe0x0 hpeq hloss hsc1x1 hsf hwr hsc1x0 hcr0x0 hDeq hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf74 hep0 ha badI hdl hratio hfixed hcf hVeq haz hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq hdenZero hg1c1x2
          · exact transportLeaf89 hh hres hep0 ha hzd badI hpb1x1 hratio hfixed hcf hVeq haz hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
          · exact transportLeaf90 hh hres hep0 ha hzd badI hpb2x1 hratio hfixed hcf hVeq haz hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf91 hh hres ha hyd badI hfixed hff hpeq hg1c1x0 hloss hsc0x1 hsf hSeq hcr1x0 hDeq hyy1 hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf92 hh ho hres hep0 hyd badI hdl hfixed hff hpe0x0 hpeq hg1c1x0 hloss hsc1x1 hsf hSeq hcr1x0 hDeq hyy1 hg1c1x2
        · exact transportLeaf93 hh ho hres hep0 hyd badI hdl hfixed hff hpeq hg1c1x0 hloss hmcap hsf hSeq hpe1x0 hcr1x0 hDeq hyy1 hg1c1x2
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact transportLeaf94 hh ho hres hyd badI hfixed hff hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c1x2
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact transportLeaf95 hh ho hres hep0 hyd hzd badI hfixed hff hpe0x0 hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hsc1x1 hsf hSeq hwr hDeq hyy1 hg1c1x2
        · exact transportLeaf82 hh ho hep0 hyd badI hdl hfixed hff hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hdenZero hg1c1x2
  · exact transportLeaf24 hg1c2x0 hfixed hchZero hchgLo

theorem TerminalPointRows.loss_I_Twelve6416 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (az orderH charge : ℤ) (hH : 16 ≤ orderH)
    (ratioOrder : 4 * az = n.secondDenominator + 4 * n.terminalDenominator +
      3 * n.terminalVOrder - n.resultantDirection - n.finalSource)
    (chargeNonnegative : 0 ≤ charge) (chargeLower : n.secondNumerator - orderH ≤ charge)
    (g1ZeroOrH : n.secondNumerator ≤ 0 ∨ orderH ≤ n.secondNumerator)
    (g1HOr2H : n.secondNumerator ≤ orderH ∨ 2 * orderH ≤ n.secondNumerator)
    (ratioGap : 16 * az ≤ 5 * orderH ∨ 6 * orderH ≤ 16 * az)
    (rho : ℤ) (hfix : orderH=4096) (azFix : az=256*rho) (dFix : n.secondDenominator=0) (cFix : charge=0) :
    24 * (n.secondNumerator - n.firstDirection) ≤ 11 * n.determinant + 33 * n.terminalDenominator + 5 * n.finalSource + 9 * n.signedCost + k.lossIBonusTwelve6416 := by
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusTwelve6416, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossITwelve6416_exterior_int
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
       charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_ext rfl) ratioGap rho hfix azFix dFix cFix
    unfold TerminalPointNumbers.signedCost
    linarith only [hgoal]
  | high =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusTwelve6416, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossITwelve6416_high_int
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
      (by have := data.high_resultant rfl (Or.inl rfl); omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap rho hfix azFix dFix cFix
    unfold TerminalPointNumbers.signedCost
    linarith only [hgoal]
  | exception =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusTwelve6416, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossITwelve6416_exception_int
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
      (by have := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap rho hfix azFix dFix cFix
    unfold TerminalPointNumbers.signedCost
    linarith only [hgoal]
  | three =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusTwelve6416, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossITwelve6416_three_int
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
      (by have := data.three_resultant rfl; omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap rho hfix azFix dFix cFix
    unfold TerminalPointNumbers.signedCost
    linarith only [hgoal]
  | one =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusTwelve6416, mul_one] at hsc hpe hpb ⊢
    have hgoal := lossITwelve6416_one_int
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
      (by have := data.one_resultant rfl; omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap rho hfix azFix dFix cFix
    unfold TerminalPointNumbers.signedCost
    linarith only [hgoal]
  | zero =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusTwelve6416, mul_one] at hsc hpe hpb ⊢
    have hgoal := lossITwelve6416_zero_int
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
      (by have := data.zero_resultant rfl; omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap rho hfix azFix dFix cFix
    unfold TerminalPointNumbers.signedCost
    linarith only [hgoal]

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
