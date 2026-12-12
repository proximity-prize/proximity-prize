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
def TerminalSiteKind.lossIBonusFixed9R21 : TerminalSiteKind → ℤ
  | .three => -27
  | .one => 26
  | .zero => 26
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

private theorem transportLeaf0 {o g1 wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ wp) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : fw = wp + (R - g1)) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 0) (u9 : o = 2 * e2 + zz) (u10 : x = e2 + wp) (u11 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11]

private theorem transportLeaf1 {a h o g1 wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ wp) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : a + h = 2 * o + yy) (u7 : ep ≤ a + 2 * R) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : x = e2 + wp) (u15 : yy ≤ 1) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf2 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  first
  | omega
  | rcases (show a ≤ (0:ℤ) ∨ (1:ℤ) ≤ a by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0]
    · rcases (show R ≤ (-1:ℤ) ∨ (0:ℤ) ≤ R by omega) with split1|split1
      · rcases (show e2 ≤ (0:ℤ) ∨ (1:ℤ) ≤ e2 by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2]
      · rcases (show ep ≤ (-1:ℤ) ∨ (0:ℤ) ≤ ep by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2]

private theorem transportLeaf3 {a o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u3 : 2 * ep ≤ k) (u4 : P = e2 + 2 * wp) (u5 : fw = wp + (R - g1)) (u6 : g - R - pb ≤ P) (u7 : g1 = 0) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : pb = 0) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf4 {h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ th - ep - h) (u4 : 0 ≤ wp) (u5 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 0) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf5 {h o g g1 yd P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th = o + 2 * g) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  first
  | omega
  | rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0]

private theorem transportLeaf6 {o g1 P wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 0) (u10 : o = 2 * e2 + zz) (u11 : x = e2 + wp) (u12 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12]

private theorem transportLeaf7 {a h o g1 P wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf8 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g + zd = g1 + yd) (u9 : g + zd ≤ wp) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zd = 0) (u19 : zz = 0) : False := by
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

private theorem transportLeaf9 {g1 chg H : ℤ} (u0 : 0 ≤ chg) (u1 : H = 512) (u2 : g1 = 0) (u3 : g1 = chg + H) : False := by
  linarith only [u0, u1, u2, u3]

private theorem transportLeaf10 {o g g1 zd wp m zz e2 k kr loss R fw x Vv sc ep chg az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : Vv = kr - 2 * x) (u8 : fw = wp + (R - g1)) (u9 : k = 2 * kr) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zd = 0) (u17 : zz = 1) : False := by
  first
  | omega
  | rcases (show az ≤ (-1:ℤ) ∨ (0:ℤ) ≤ az by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0]
    · rcases (show e2 ≤ (-1:ℤ) ∨ (0:ℤ) ≤ e2 by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0, split1]
      · rcases (show fw ≤ (-1:ℤ) ∨ (0:ℤ) ≤ fw by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0, split1, split2]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0, split1, split2]

private theorem transportLeaf11 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u2 : 2 * ep ≤ k) (u3 : ep ≤ th - m) (u4 : fw = wp + (R - g1)) (u5 : loss = -(o + 2 * fw)) (u6 : loss ≤ 2 * m - th) (u7 : o = 2 * e2 + zz) (u8 : th = o + 2 * g) (u9 : th ≤ 2 * m) (u10 : wp = g + zd) (u11 : x = e2 + wp) (u12 : zd = 0) (u13 : zz = 1) : False := by
  first
  | omega
  | rcases (show x ≤ (-1:ℤ) ∨ (0:ℤ) ≤ x by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0]
    · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1]

private theorem transportLeaf12 {a h o g g1 zd wp m yy zz e2 th k kr loss R fw x Vv sc ep chg az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u6 : Vv = kr - 2 * x) (u7 : a + h = 2 * o + yy) (u8 : az = 32 * rho) (u9 : fw = wp + (R - g1)) (u10 : g1 = 0) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : th ≤ 2 * m) (u19 : wp = g + zd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zd = 0) (u23 : zz = 1) : False := by
  first
  | omega
  | rcases (show x ≤ (-1:ℤ) ∨ (0:ℤ) ≤ x by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0]
    · rcases (show rho ≤ (0:ℤ) ∨ (1:ℤ) ≤ rho by omega) with split1|split1
      · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1]

private theorem transportLeaf13 {o g1 yd zd wp m zz e2 k kr loss R fw x Vv sc ep chg az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : Vv = kr - 2 * x) (u8 : fw = wp + (R - g1)) (u9 : g1 = 0) (u10 : k = 2 * kr) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 0) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : zd = 0) (u18 : zz = 1) : False := by
  first
  | omega
  | rcases (show az ≤ (-1:ℤ) ∨ (0:ℤ) ≤ az by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0]
    · rcases (show e2 ≤ (-1:ℤ) ∨ (0:ℤ) ≤ e2 by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1]
      · rcases (show R ≤ (-1:ℤ) ∨ (0:ℤ) ≤ R by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2]

private theorem transportLeaf14 {a h o g g1 yd zd wp m yy zz e2 th k kr loss R fw x Vv sc ep chg az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g1) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u8 : Vv = kr - 2 * x) (u9 : a + h = 2 * o + yy) (u10 : ep ≤ a + 2 * R) (u11 : ep ≤ th - m) (u12 : fw = wp + (R - g1)) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th = o + 2 * g) (u18 : th ≤ 2 * m) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zd = 0) (u23 : zz = 1) : False := by
  first
  | omega
  | rcases (show yd ≤ (0:ℤ) ∨ (1:ℤ) ≤ yd by omega) with split0|split0
    · rcases (show e2 ≤ (-1:ℤ) ∨ (0:ℤ) ≤ e2 by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1]
      · rcases (show g ≤ (-1:ℤ) ∨ (0:ℤ) ≤ g by omega) with split2|split2
        · rcases (show e2 ≤ (0:ℤ) ∨ (1:ℤ) ≤ e2 by omega) with split3|split3
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3]
          · rcases (show g ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ g by omega) with split4|split4
            · rcases (show az ≤ (-1:ℤ) ∨ (0:ℤ) ≤ az by omega) with split5|split5
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3, split4, split5]
              · rcases (show e2 ≤ (1:ℤ) ∨ (2:ℤ) ≤ e2 by omega) with split6|split6
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3, split4, split5, split6]
                · rcases (show az ≤ (0:ℤ) ∨ (1:ℤ) ≤ az by omega) with split7|split7
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3, split4, split5, split6, split7]
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3, split4, split5, split6, split7]
            · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split5|split5
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3, split4, split5]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3, split4, split5]
        · rcases (show e2 ≤ (1:ℤ) ∨ (2:ℤ) ≤ e2 by omega) with split3|split3
          · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split4|split4
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3, split4]
            · rcases (show az ≤ (0:ℤ) ∨ (1:ℤ) ≤ az by omega) with split5|split5
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3, split4, split5]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3, split4, split5]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0]

private theorem transportLeaf15 {a o g g1 yd zd P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u3 : 2 * ep ≤ k) (u4 : P = e2 + 2 * wp) (u5 : fw = wp + (R - g1)) (u6 : g - R - pb ≤ P) (u7 : g1 + yd ≤ g + zd) (u8 : g1 = 0) (u9 : loss = -(o + 2 * fw)) (u10 : o = 2 * e2 + zz) (u11 : pb = 0) (u12 : th - m - a = 2 * R) (u13 : th = o + 2 * g) (u14 : th ≤ 2 * m) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : zd = 0) (u18 : zz = 1) : False := by
  first
  | omega
  | rcases (show R ≤ (0:ℤ) ∨ (1:ℤ) ≤ R by omega) with split0|split0
    · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0]

private theorem transportLeaf16 {a h o g g1 P wp m yy zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ th - ep - h) (u4 : 0 ≤ yy) (u5 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 0) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : th ≤ 2 * m) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  first
  | omega
  | rcases (show e2 ≤ (-1:ℤ) ∨ (0:ℤ) ≤ e2 by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]
    · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1]
      · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split2|split2
        · rcases (show wp ≤ (0:ℤ) ∨ (1:ℤ) ≤ wp by omega) with split3|split3
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3]
          · rcases (show g ≤ (-1:ℤ) ∨ (0:ℤ) ≤ g by omega) with split4|split4
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2]

private theorem transportLeaf17 {a h o g g1 P wp m yy zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ th - ep - h) (u4 : 0 ≤ yy) (u5 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : th ≤ 2 * m) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  first
  | omega
  | rcases (show pb ≤ (0:ℤ) ∨ (1:ℤ) ≤ pb by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]
    · rcases (show e2 ≤ (-1:ℤ) ∨ (0:ℤ) ≤ e2 by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1]
      · rcases (show R ≤ (0:ℤ) ∨ (1:ℤ) ≤ R by omega) with split2|split2
        · rcases (show P ≤ (-1:ℤ) ∨ (0:ℤ) ≤ P by omega) with split3|split3
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3]
          · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split4|split4
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4]
            · rcases (show wp ≤ (0:ℤ) ∨ (1:ℤ) ≤ wp by omega) with split5|split5
              · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split6|split6
                · rcases (show e2 ≤ (0:ℤ) ∨ (1:ℤ) ≤ e2 by omega) with split7|split7
                  · rcases (show R ≤ (-1:ℤ) ∨ (0:ℤ) ≤ R by omega) with split8|split8
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7]
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2]

private theorem transportLeaf18 {o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg az : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u3 : 2 * ep ≤ k) (u4 : 2 * m ≤ th) (u5 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u6 : Vv = kr - 2 * x) (u7 : fw = wp + (R - g1)) (u8 : g + zd ≤ wp) (u9 : k = 2 * kr) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th = o + 2 * g) (u15 : x = e2 + wp) (u16 : zd = 0) (u17 : zz = 1) : False := by
  first
  | omega
  | rcases (show az ≤ (-1:ℤ) ∨ (0:ℤ) ≤ az by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0]
    · rcases (show x ≤ (-1:ℤ) ∨ (0:ℤ) ≤ x by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0, split1]
      · rcases (show Vv ≤ (0:ℤ) ∨ (1:ℤ) ≤ Vv by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0, split1, split2]
        · rcases (show az ≤ (0:ℤ) ∨ (1:ℤ) ≤ az by omega) with split3|split3
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0, split1, split2, split3]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0, split1, split2, split3]

private theorem transportLeaf19 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u3 : 2 * ep ≤ k) (u4 : ep ≤ th - m) (u5 : fw = wp + (R - g1)) (u6 : g + zd ≤ wp) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th) (u9 : o = 2 * e2 + zz) (u10 : th = o + 2 * g) (u11 : th ≤ 2 * m) (u12 : x = e2 + wp) (u13 : zz = 1) : False := by
  first
  | omega
  | rcases (show x ≤ (-1:ℤ) ∨ (0:ℤ) ≤ x by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0]
    · rcases (show g1 ≤ (0:ℤ) ∨ (1:ℤ) ≤ g1 by omega) with split1|split1
      · rcases (show wp ≤ (0:ℤ) ∨ (1:ℤ) ≤ wp by omega) with split2|split2
        · rcases (show g ≤ (-1:ℤ) ∨ (0:ℤ) ≤ g by omega) with split3|split3
          · rcases (show e2 ≤ (0:ℤ) ∨ (1:ℤ) ≤ e2 by omega) with split4|split4
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4]
            · rcases (show R ≤ (0:ℤ) ∨ (1:ℤ) ≤ R by omega) with split5|split5
              · rcases (show fw ≤ (-1:ℤ) ∨ (0:ℤ) ≤ fw by omega) with split6|split6
                · rcases (show loss ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ loss by omega) with split7|split7
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7]
                  · rcases (show zd ≤ (0:ℤ) ∨ (1:ℤ) ≤ zd by omega) with split8|split8
                    · rcases (show x ≤ (0:ℤ) ∨ (1:ℤ) ≤ x by omega) with split9|split9
                      · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split10|split10
                        · rcases (show g ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ g by omega) with split11|split11
                          · rcases (show e2 ≤ (1:ℤ) ∨ (2:ℤ) ≤ e2 by omega) with split12|split12
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                            · rcases (show g ≤ (-3:ℤ) ∨ (-2:ℤ) ≤ g by omega) with split13|split13
                              · rcases (show e2 ≤ (2:ℤ) ∨ (3:ℤ) ≤ e2 by omega) with split14|split14
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                                · rcases (show g ≤ (-4:ℤ) ∨ (-3:ℤ) ≤ g by omega) with split15|split15
                                  · rcases (show e2 ≤ (3:ℤ) ∨ (4:ℤ) ≤ e2 by omega) with split16|split16
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                    · rcases (show g ≤ (-5:ℤ) ∨ (-4:ℤ) ≤ g by omega) with split17|split17
                                      · rcases (show e2 ≤ (4:ℤ) ∨ (5:ℤ) ≤ e2 by omega) with split18|split18
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                        · rcases (show g ≤ (-6:ℤ) ∨ (-5:ℤ) ≤ g by omega) with split19|split19
                                          · rcases (show e2 ≤ (5:ℤ) ∨ (6:ℤ) ≤ e2 by omega) with split20|split20
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                            · rcases (show g ≤ (-7:ℤ) ∨ (-6:ℤ) ≤ g by omega) with split21|split21
                                              · rcases (show e2 ≤ (6:ℤ) ∨ (7:ℤ) ≤ e2 by omega) with split22|split22
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                                · rcases (show g ≤ (-8:ℤ) ∨ (-7:ℤ) ≤ g by omega) with split23|split23
                                                  · rcases (show e2 ≤ (7:ℤ) ∨ (8:ℤ) ≤ e2 by omega) with split24|split24
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                    · rcases (show g ≤ (-9:ℤ) ∨ (-8:ℤ) ≤ g by omega) with split25|split25
                                                      · rcases (show e2 ≤ (8:ℤ) ∨ (9:ℤ) ≤ e2 by omega) with split26|split26
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                        · rcases (show g ≤ (-10:ℤ) ∨ (-9:ℤ) ≤ g by omega) with split27|split27
                                                          · rcases (show e2 ≤ (9:ℤ) ∨ (10:ℤ) ≤ e2 by omega) with split28|split28
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                            · rcases (show g ≤ (-11:ℤ) ∨ (-10:ℤ) ≤ g by omega) with split29|split29
                                                              · rcases (show e2 ≤ (10:ℤ) ∨ (11:ℤ) ≤ e2 by omega) with split30|split30
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                                · rcases (show g ≤ (-12:ℤ) ∨ (-11:ℤ) ≤ g by omega) with split31|split31
                                                                  · rcases (show e2 ≤ (11:ℤ) ∨ (12:ℤ) ≤ e2 by omega) with split32|split32
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                    · grind
                                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31]
                                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29]
                                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27]
                                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25]
                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23]
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21]
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17]
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5]
          · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split4|split4
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4]
        · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split3|split3
          · rcases (show R ≤ (0:ℤ) ∨ (1:ℤ) ≤ R by omega) with split4|split4
            · rcases (show loss ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ loss by omega) with split5|split5
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5]
              · rcases (show g ≤ (0:ℤ) ∨ (1:ℤ) ≤ g by omega) with split6|split6
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6]
                · rcases (show x ≤ (0:ℤ) ∨ (1:ℤ) ≤ x by omega) with split7|split7
                  · rcases (show wp ≤ (1:ℤ) ∨ (2:ℤ) ≤ wp by omega) with split8|split8
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                    · rcases (show g ≤ (1:ℤ) ∨ (2:ℤ) ≤ g by omega) with split9|split9
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                      · rcases (show wp ≤ (2:ℤ) ∨ (3:ℤ) ≤ wp by omega) with split10|split10
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                        · rcases (show g ≤ (2:ℤ) ∨ (3:ℤ) ≤ g by omega) with split11|split11
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                          · rcases (show wp ≤ (3:ℤ) ∨ (4:ℤ) ≤ wp by omega) with split12|split12
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                            · rcases (show g ≤ (3:ℤ) ∨ (4:ℤ) ≤ g by omega) with split13|split13
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                              · rcases (show wp ≤ (4:ℤ) ∨ (5:ℤ) ≤ wp by omega) with split14|split14
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                                · rcases (show g ≤ (4:ℤ) ∨ (5:ℤ) ≤ g by omega) with split15|split15
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                                  · rcases (show wp ≤ (5:ℤ) ∨ (6:ℤ) ≤ wp by omega) with split16|split16
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                    · rcases (show g ≤ (5:ℤ) ∨ (6:ℤ) ≤ g by omega) with split17|split17
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17]
                                      · rcases (show wp ≤ (6:ℤ) ∨ (7:ℤ) ≤ wp by omega) with split18|split18
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                        · rcases (show g ≤ (6:ℤ) ∨ (7:ℤ) ≤ g by omega) with split19|split19
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                          · rcases (show wp ≤ (7:ℤ) ∨ (8:ℤ) ≤ wp by omega) with split20|split20
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                            · rcases (show g ≤ (7:ℤ) ∨ (8:ℤ) ≤ g by omega) with split21|split21
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21]
                                              · rcases (show wp ≤ (8:ℤ) ∨ (9:ℤ) ≤ wp by omega) with split22|split22
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                                · rcases (show g ≤ (8:ℤ) ∨ (9:ℤ) ≤ g by omega) with split23|split23
                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23]
                                                  · rcases (show wp ≤ (9:ℤ) ∨ (10:ℤ) ≤ wp by omega) with split24|split24
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                    · rcases (show g ≤ (9:ℤ) ∨ (10:ℤ) ≤ g by omega) with split25|split25
                                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25]
                                                      · rcases (show wp ≤ (10:ℤ) ∨ (11:ℤ) ≤ wp by omega) with split26|split26
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                        · rcases (show g ≤ (10:ℤ) ∨ (11:ℤ) ≤ g by omega) with split27|split27
                                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27]
                                                          · rcases (show wp ≤ (11:ℤ) ∨ (12:ℤ) ≤ wp by omega) with split28|split28
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                            · rcases (show g ≤ (11:ℤ) ∨ (12:ℤ) ≤ g by omega) with split29|split29
                                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29]
                                                              · rcases (show wp ≤ (12:ℤ) ∨ (13:ℤ) ≤ wp by omega) with split30|split30
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                                · rcases (show g ≤ (12:ℤ) ∨ (13:ℤ) ≤ g by omega) with split31|split31
                                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31]
                                                                  · rcases (show wp ≤ (13:ℤ) ∨ (14:ℤ) ≤ wp by omega) with split32|split32
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                    · grind
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3]
      · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split2|split2
        · rcases (show zd ≤ (0:ℤ) ∨ (1:ℤ) ≤ zd by omega) with split3|split3
          · rcases (show g ≤ (12:ℤ) ∨ (13:ℤ) ≤ g by omega) with split4|split4
            · rcases (show fw ≤ (12:ℤ) ∨ (13:ℤ) ≤ fw by omega) with split5|split5
              · rcases (show loss ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ loss by omega) with split6|split6
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6]
                · rcases (show g ≤ (10:ℤ) ∨ (11:ℤ) ≤ g by omega) with split7|split7
                  · rcases (show fw ≤ (10:ℤ) ∨ (11:ℤ) ≤ fw by omega) with split8|split8
                    · rcases (show g ≤ (9:ℤ) ∨ (10:ℤ) ≤ g by omega) with split9|split9
                      · rcases (show fw ≤ (9:ℤ) ∨ (10:ℤ) ≤ fw by omega) with split10|split10
                        · rcases (show g ≤ (8:ℤ) ∨ (9:ℤ) ≤ g by omega) with split11|split11
                          · rcases (show fw ≤ (8:ℤ) ∨ (9:ℤ) ≤ fw by omega) with split12|split12
                            · rcases (show g ≤ (7:ℤ) ∨ (8:ℤ) ≤ g by omega) with split13|split13
                              · rcases (show fw ≤ (7:ℤ) ∨ (8:ℤ) ≤ fw by omega) with split14|split14
                                · rcases (show g ≤ (6:ℤ) ∨ (7:ℤ) ≤ g by omega) with split15|split15
                                  · rcases (show fw ≤ (6:ℤ) ∨ (7:ℤ) ≤ fw by omega) with split16|split16
                                    · rcases (show g ≤ (5:ℤ) ∨ (6:ℤ) ≤ g by omega) with split17|split17
                                      · rcases (show fw ≤ (5:ℤ) ∨ (6:ℤ) ≤ fw by omega) with split18|split18
                                        · rcases (show g ≤ (4:ℤ) ∨ (5:ℤ) ≤ g by omega) with split19|split19
                                          · rcases (show fw ≤ (4:ℤ) ∨ (5:ℤ) ≤ fw by omega) with split20|split20
                                            · rcases (show g ≤ (3:ℤ) ∨ (4:ℤ) ≤ g by omega) with split21|split21
                                              · rcases (show fw ≤ (3:ℤ) ∨ (4:ℤ) ≤ fw by omega) with split22|split22
                                                · rcases (show g ≤ (2:ℤ) ∨ (3:ℤ) ≤ g by omega) with split23|split23
                                                  · rcases (show fw ≤ (2:ℤ) ∨ (3:ℤ) ≤ fw by omega) with split24|split24
                                                    · rcases (show g ≤ (1:ℤ) ∨ (2:ℤ) ≤ g by omega) with split25|split25
                                                      · rcases (show fw ≤ (1:ℤ) ∨ (2:ℤ) ≤ fw by omega) with split26|split26
                                                        · rcases (show g ≤ (0:ℤ) ∨ (1:ℤ) ≤ g by omega) with split27|split27
                                                          · rcases (show fw ≤ (0:ℤ) ∨ (1:ℤ) ≤ fw by omega) with split28|split28
                                                            · rcases (show g ≤ (-1:ℤ) ∨ (0:ℤ) ≤ g by omega) with split29|split29
                                                              · rcases (show e2 ≤ (0:ℤ) ∨ (1:ℤ) ≤ e2 by omega) with split30|split30
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                                · rcases (show g ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ g by omega) with split31|split31
                                                                  · rcases (show e2 ≤ (1:ℤ) ∨ (2:ℤ) ≤ e2 by omega) with split32|split32
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                    · grind
                                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31]
                                                              · rcases (show wp ≤ (0:ℤ) ∨ (1:ℤ) ≤ wp by omega) with split30|split30
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                          · rcases (show wp ≤ (1:ℤ) ∨ (2:ℤ) ≤ wp by omega) with split28|split28
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                      · rcases (show wp ≤ (2:ℤ) ∨ (3:ℤ) ≤ wp by omega) with split26|split26
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                  · rcases (show wp ≤ (3:ℤ) ∨ (4:ℤ) ≤ wp by omega) with split24|split24
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                              · rcases (show wp ≤ (4:ℤ) ∨ (5:ℤ) ≤ wp by omega) with split22|split22
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                          · rcases (show wp ≤ (5:ℤ) ∨ (6:ℤ) ≤ wp by omega) with split20|split20
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                      · rcases (show wp ≤ (6:ℤ) ∨ (7:ℤ) ≤ wp by omega) with split18|split18
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                  · rcases (show wp ≤ (7:ℤ) ∨ (8:ℤ) ≤ wp by omega) with split16|split16
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                              · rcases (show wp ≤ (8:ℤ) ∨ (9:ℤ) ≤ wp by omega) with split14|split14
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                          · rcases (show wp ≤ (9:ℤ) ∨ (10:ℤ) ≤ wp by omega) with split12|split12
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                      · rcases (show wp ≤ (10:ℤ) ∨ (11:ℤ) ≤ wp by omega) with split10|split10
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                  · rcases (show wp ≤ (11:ℤ) ∨ (12:ℤ) ≤ wp by omega) with split8|split8
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                    · rcases (show g ≤ (11:ℤ) ∨ (12:ℤ) ≤ g by omega) with split9|split9
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                      · rcases (show wp ≤ (12:ℤ) ∨ (13:ℤ) ≤ wp by omega) with split10|split10
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5]
            · rcases (show loss ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ loss by omega) with split5|split5
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5]
              · rcases (show g ≤ (13:ℤ) ∨ (14:ℤ) ≤ g by omega) with split6|split6
                · rcases (show wp ≤ (13:ℤ) ∨ (14:ℤ) ≤ wp by omega) with split7|split7
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7]
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7]
                · rcases (show x ≤ (0:ℤ) ∨ (1:ℤ) ≤ x by omega) with split7|split7
                  · rcases (show wp ≤ (14:ℤ) ∨ (15:ℤ) ≤ wp by omega) with split8|split8
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                    · rcases (show fw ≤ (14:ℤ) ∨ (15:ℤ) ≤ fw by omega) with split9|split9
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                      · rcases (show R ≤ (10:ℤ) ∨ (11:ℤ) ≤ R by omega) with split10|split10
                        · rcases (show g ≤ (14:ℤ) ∨ (15:ℤ) ≤ g by omega) with split11|split11
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                          · rcases (show wp ≤ (15:ℤ) ∨ (16:ℤ) ≤ wp by omega) with split12|split12
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                            · rcases (show g ≤ (15:ℤ) ∨ (16:ℤ) ≤ g by omega) with split13|split13
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                              · rcases (show wp ≤ (16:ℤ) ∨ (17:ℤ) ≤ wp by omega) with split14|split14
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                                · rcases (show g ≤ (16:ℤ) ∨ (17:ℤ) ≤ g by omega) with split15|split15
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                                  · rcases (show wp ≤ (17:ℤ) ∨ (18:ℤ) ≤ wp by omega) with split16|split16
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                    · rcases (show g ≤ (17:ℤ) ∨ (18:ℤ) ≤ g by omega) with split17|split17
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17]
                                      · rcases (show wp ≤ (18:ℤ) ∨ (19:ℤ) ≤ wp by omega) with split18|split18
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                        · rcases (show g ≤ (18:ℤ) ∨ (19:ℤ) ≤ g by omega) with split19|split19
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                          · rcases (show wp ≤ (19:ℤ) ∨ (20:ℤ) ≤ wp by omega) with split20|split20
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                            · rcases (show g ≤ (19:ℤ) ∨ (20:ℤ) ≤ g by omega) with split21|split21
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21]
                                              · rcases (show wp ≤ (20:ℤ) ∨ (21:ℤ) ≤ wp by omega) with split22|split22
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                                · rcases (show g ≤ (20:ℤ) ∨ (21:ℤ) ≤ g by omega) with split23|split23
                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23]
                                                  · rcases (show wp ≤ (21:ℤ) ∨ (22:ℤ) ≤ wp by omega) with split24|split24
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                    · rcases (show g ≤ (21:ℤ) ∨ (22:ℤ) ≤ g by omega) with split25|split25
                                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25]
                                                      · rcases (show wp ≤ (22:ℤ) ∨ (23:ℤ) ≤ wp by omega) with split26|split26
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                        · rcases (show g ≤ (22:ℤ) ∨ (23:ℤ) ≤ g by omega) with split27|split27
                                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27]
                                                          · rcases (show wp ≤ (23:ℤ) ∨ (24:ℤ) ≤ wp by omega) with split28|split28
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                            · rcases (show g ≤ (23:ℤ) ∨ (24:ℤ) ≤ g by omega) with split29|split29
                                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29]
                                                              · rcases (show wp ≤ (24:ℤ) ∨ (25:ℤ) ≤ wp by omega) with split30|split30
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                                · rcases (show g ≤ (24:ℤ) ∨ (25:ℤ) ≤ g by omega) with split31|split31
                                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31]
                                                                  · rcases (show wp ≤ (25:ℤ) ∨ (26:ℤ) ≤ wp by omega) with split32|split32
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                    · grind
                        · rcases (show g ≤ (25:ℤ) ∨ (26:ℤ) ≤ g by omega) with split11|split11
                          · rcases (show fw ≤ (25:ℤ) ∨ (26:ℤ) ≤ fw by omega) with split12|split12
                            · rcases (show g ≤ (24:ℤ) ∨ (25:ℤ) ≤ g by omega) with split13|split13
                              · rcases (show fw ≤ (24:ℤ) ∨ (25:ℤ) ≤ fw by omega) with split14|split14
                                · rcases (show g ≤ (23:ℤ) ∨ (24:ℤ) ≤ g by omega) with split15|split15
                                  · rcases (show fw ≤ (23:ℤ) ∨ (24:ℤ) ≤ fw by omega) with split16|split16
                                    · rcases (show g ≤ (22:ℤ) ∨ (23:ℤ) ≤ g by omega) with split17|split17
                                      · rcases (show fw ≤ (22:ℤ) ∨ (23:ℤ) ≤ fw by omega) with split18|split18
                                        · rcases (show g ≤ (21:ℤ) ∨ (22:ℤ) ≤ g by omega) with split19|split19
                                          · rcases (show fw ≤ (21:ℤ) ∨ (22:ℤ) ≤ fw by omega) with split20|split20
                                            · rcases (show g ≤ (20:ℤ) ∨ (21:ℤ) ≤ g by omega) with split21|split21
                                              · rcases (show fw ≤ (20:ℤ) ∨ (21:ℤ) ≤ fw by omega) with split22|split22
                                                · rcases (show g ≤ (19:ℤ) ∨ (20:ℤ) ≤ g by omega) with split23|split23
                                                  · rcases (show fw ≤ (19:ℤ) ∨ (20:ℤ) ≤ fw by omega) with split24|split24
                                                    · rcases (show g ≤ (18:ℤ) ∨ (19:ℤ) ≤ g by omega) with split25|split25
                                                      · rcases (show fw ≤ (18:ℤ) ∨ (19:ℤ) ≤ fw by omega) with split26|split26
                                                        · rcases (show g ≤ (17:ℤ) ∨ (18:ℤ) ≤ g by omega) with split27|split27
                                                          · rcases (show fw ≤ (17:ℤ) ∨ (18:ℤ) ≤ fw by omega) with split28|split28
                                                            · rcases (show g ≤ (16:ℤ) ∨ (17:ℤ) ≤ g by omega) with split29|split29
                                                              · rcases (show fw ≤ (16:ℤ) ∨ (17:ℤ) ≤ fw by omega) with split30|split30
                                                                · rcases (show g ≤ (15:ℤ) ∨ (16:ℤ) ≤ g by omega) with split31|split31
                                                                  · rcases (show fw ≤ (15:ℤ) ∨ (16:ℤ) ≤ fw by omega) with split32|split32
                                                                    · grind
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                  · rcases (show wp ≤ (16:ℤ) ∨ (17:ℤ) ≤ wp by omega) with split32|split32
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                              · rcases (show wp ≤ (17:ℤ) ∨ (18:ℤ) ≤ wp by omega) with split30|split30
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                          · rcases (show wp ≤ (18:ℤ) ∨ (19:ℤ) ≤ wp by omega) with split28|split28
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                      · rcases (show wp ≤ (19:ℤ) ∨ (20:ℤ) ≤ wp by omega) with split26|split26
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                  · rcases (show wp ≤ (20:ℤ) ∨ (21:ℤ) ≤ wp by omega) with split24|split24
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                              · rcases (show wp ≤ (21:ℤ) ∨ (22:ℤ) ≤ wp by omega) with split22|split22
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                          · rcases (show wp ≤ (22:ℤ) ∨ (23:ℤ) ≤ wp by omega) with split20|split20
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                      · rcases (show wp ≤ (23:ℤ) ∨ (24:ℤ) ≤ wp by omega) with split18|split18
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                  · rcases (show wp ≤ (24:ℤ) ∨ (25:ℤ) ≤ wp by omega) with split16|split16
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                              · rcases (show wp ≤ (25:ℤ) ∨ (26:ℤ) ≤ wp by omega) with split14|split14
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                          · rcases (show wp ≤ (26:ℤ) ∨ (27:ℤ) ≤ wp by omega) with split12|split12
                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                            · rcases (show g ≤ (26:ℤ) ∨ (27:ℤ) ≤ g by omega) with split13|split13
                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13]
                              · rcases (show wp ≤ (27:ℤ) ∨ (28:ℤ) ≤ wp by omega) with split14|split14
                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14]
                                · rcases (show g ≤ (27:ℤ) ∨ (28:ℤ) ≤ g by omega) with split15|split15
                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15]
                                  · rcases (show wp ≤ (28:ℤ) ∨ (29:ℤ) ≤ wp by omega) with split16|split16
                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16]
                                    · rcases (show g ≤ (28:ℤ) ∨ (29:ℤ) ≤ g by omega) with split17|split17
                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17]
                                      · rcases (show wp ≤ (29:ℤ) ∨ (30:ℤ) ≤ wp by omega) with split18|split18
                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18]
                                        · rcases (show g ≤ (29:ℤ) ∨ (30:ℤ) ≤ g by omega) with split19|split19
                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19]
                                          · rcases (show wp ≤ (30:ℤ) ∨ (31:ℤ) ≤ wp by omega) with split20|split20
                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20]
                                            · rcases (show g ≤ (30:ℤ) ∨ (31:ℤ) ≤ g by omega) with split21|split21
                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21]
                                              · rcases (show wp ≤ (31:ℤ) ∨ (32:ℤ) ≤ wp by omega) with split22|split22
                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22]
                                                · rcases (show g ≤ (31:ℤ) ∨ (32:ℤ) ≤ g by omega) with split23|split23
                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23]
                                                  · rcases (show wp ≤ (32:ℤ) ∨ (33:ℤ) ≤ wp by omega) with split24|split24
                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24]
                                                    · rcases (show g ≤ (32:ℤ) ∨ (33:ℤ) ≤ g by omega) with split25|split25
                                                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25]
                                                      · rcases (show wp ≤ (33:ℤ) ∨ (34:ℤ) ≤ wp by omega) with split26|split26
                                                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26]
                                                        · rcases (show g ≤ (33:ℤ) ∨ (34:ℤ) ≤ g by omega) with split27|split27
                                                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27]
                                                          · rcases (show wp ≤ (34:ℤ) ∨ (35:ℤ) ≤ wp by omega) with split28|split28
                                                            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28]
                                                            · rcases (show g ≤ (34:ℤ) ∨ (35:ℤ) ≤ g by omega) with split29|split29
                                                              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29]
                                                              · rcases (show wp ≤ (35:ℤ) ∨ (36:ℤ) ≤ wp by omega) with split30|split30
                                                                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30]
                                                                · rcases (show g ≤ (35:ℤ) ∨ (36:ℤ) ≤ g by omega) with split31|split31
                                                                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31]
                                                                  · rcases (show wp ≤ (36:ℤ) ∨ (37:ℤ) ≤ wp by omega) with split32|split32
                                                                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23, split24, split25, split26, split27, split28, split29, split30, split31, split32]
                                                                    · grind
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3, split4, split5, split6, split7]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2, split3]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0, split1, split2]

private theorem transportLeaf20 {a h o g g1 zd wp m yy zz e2 th k kr loss R fw x Vv sc ep chg az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u6 : Vv = kr - 2 * x) (u7 : a + h = 2 * o + yy) (u8 : az = 32 * rho) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 = 0) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : th ≤ 2 * m) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zd = 0) (u23 : zz = 1) : False := by
  first
  | omega
  | rcases (show rho ≤ (-1:ℤ) ∨ (0:ℤ) ≤ rho by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0]
    · rcases (show x ≤ (-1:ℤ) ∨ (0:ℤ) ≤ x by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1]
      · rcases (show rho ≤ (0:ℤ) ∨ (1:ℤ) ≤ rho by omega) with split2|split2
        · rcases (show kr ≤ (0:ℤ) ∨ (1:ℤ) ≤ kr by omega) with split3|split3
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2]

private theorem transportLeaf21 {g1 chg H : ℤ} (u0 : H = 512) (u1 : chg = 0) (u2 : g1 = H) (u3 : g1 = chg) : False := by
  linarith only [u0, u1, u2, u3]

private theorem transportLeaf22 {o g g1 zd wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 0) (u10 : o = 2 * e2 + zz) (u11 : wp = g + zd) (u12 : x = e2 + wp) (u13 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf23 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u3 : 2 * ep ≤ k) (u4 : ep ≤ th - m) (u5 : fw = wp + (R - g1)) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 2 * m - th) (u8 : m ≤ 2 * th) (u9 : o = 2 * e2 + zz) (u10 : th = o + 2 * g) (u11 : wp = g + zd) (u12 : x = e2 + wp) (u13 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf24 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 0 ≤ zd) (u3 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u6 : H = 512) (u7 : P = e2 + 2 * wp) (u8 : Vv = kr - 2 * x) (u9 : az = 32 * rho) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = H) (u13 : k = 2 * kr) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : m ≤ 2 * th) (u17 : o = 2 * e2 + zz) (u18 : pb = 0) (u19 : sc = k + R - g1) (u20 : th - m - a = 2 * R) (u21 : th = o + 2 * g) (u22 : wp = g + zd) (u23 : x = e2 + wp) (u24 : zz = 0) : False := by
  first
  | omega
  | rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]

private theorem transportLeaf25 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 0 ≤ h) (u3 : 0 ≤ zd) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u8 : H = 512) (u9 : P = e2 + 2 * wp) (u10 : Vv = kr - 2 * x) (u11 : az = 32 * rho) (u12 : fw = wp + (R - g1)) (u13 : g - R - pb ≤ P) (u14 : g1 = H) (u15 : k = 2 * kr) (u16 : loss = -(o + 2 * fw)) (u17 : loss ≤ 2 * m - th) (u18 : m ≤ 2 * th) (u19 : o = 2 * e2 + zz) (u20 : sc = k + R - g1) (u21 : th - m - a = 2 * R) (u22 : th = o + 2 * g) (u23 : wp = g + zd) (u24 : x = e2 + wp) (u25 : zz = 0) : False := by
  first
  | omega
  | rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0]

private theorem transportLeaf26 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 0 ≤ h) (u3 : 0 ≤ th - ep - h) (u4 : 0 ≤ zd) (u5 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u9 : H = 512) (u10 : P = e2 + 2 * wp) (u11 : Vv = kr - 2 * x) (u12 : az = 32 * rho) (u13 : fw = wp + (R - g1)) (u14 : g - R - pb ≤ P) (u15 : g1 = H) (u16 : k = 2 * kr) (u17 : loss = -(o + 2 * fw)) (u18 : loss ≤ 2 * m - th) (u19 : o = 2 * e2 + zz) (u20 : sc = k + R - g1) (u21 : th - m - a = 2 * R) (u22 : th = o + 2 * g) (u23 : wp = g + zd) (u24 : x = e2 + wp) (u25 : zz = 0) : False := by
  first
  | omega
  | rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0]
    · rcases (show pb ≤ (0:ℤ) ∨ (1:ℤ) ≤ pb by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0, split1]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, split0, split1]

private theorem transportLeaf27 {o g1 yd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : H = 512) (u7 : fw = wp + (R - g1)) (u8 : g1 = H) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : o = 2 * e2 + zz) (u12 : wp = g1 + yd) (u13 : x = e2 + wp) (u14 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf28 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : H = 512) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g1 = H) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf29 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : H = 512) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : pb = 0) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf30 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf31 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf32 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : ep ≤ th - m) (u7 : fw = wp + (R - g1)) (u8 : g + zd ≤ wp) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : o = 2 * e2 + zz) (u12 : th = o + 2 * g) (u13 : x = e2 + wp) (u14 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf33 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : H = 512) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf34 {g1 chg H : ℤ} (u0 : 2 * H ≤ g1) (u1 : H = 512) (u2 : chg = 0) (u3 : g1 - H ≤ chg) : False := by
  linarith only [u0, u1, u2, u3]

private theorem transportLeaf35 {o g1 wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ wp) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : fw = wp + (R - g1)) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 0) (u9 : o = 2 * e2 + zz) (u10 : x = e2 + wp) (u11 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11]

private theorem transportLeaf36 {a h o g1 wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ wp) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : a + h = 2 * o + yy) (u7 : ep ≤ a + 2 * R) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : x = e2 + wp) (u15 : yy ≤ 1) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf37 {a o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ wp) (u3 : 0 ≤ zd) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : a = 0) (u7 : fw = wp + (R - g1)) (u8 : g1 = 0) (u9 : loss = -(o + 2 * fw)) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : th - m - a = 2 * R) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf38 {a o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ wp) (u3 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : P = e2 + 2 * wp) (u6 : a = 0) (u7 : fw = wp + (R - g1)) (u8 : g - R - pb ≤ P) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : pb = 0) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf39 {a h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ wp) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : P = e2 + 2 * wp) (u8 : a = 0) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf40 {a h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ wp) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : P = e2 + 2 * wp) (u8 : a = 0) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf41 {o g1 P wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 0) (u10 : o = 2 * e2 + zz) (u11 : x = e2 + wp) (u12 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12]

private theorem transportLeaf42 {a h o g1 P wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf43 {a o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u3 : 2 * ep ≤ k) (u4 : a = 0) (u5 : fw = wp + (R - g1)) (u6 : g + zd ≤ wp) (u7 : g1 = 0) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : th - m - a = 2 * R) (u13 : th = o + 2 * g) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf44 {o g1 P wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 0) (u10 : o = 2 * e2 + zz) (u11 : x = e2 + wp) (u12 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12]

private theorem transportLeaf45 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : P = e2 + 2 * wp) (u7 : ep ≤ th - m) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : o = 2 * e2 + zz) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf46 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u3 : 2 * ep ≤ k) (u4 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u5 : H = 512) (u6 : Vv = kr - 2 * x) (u7 : a = 0) (u8 : az = 32 * rho) (u9 : fw = wp + (R - g1)) (u10 : g1 = H) (u11 : k = 2 * kr) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g + zd) (u20 : x = e2 + wp) (u21 : zz = 1) : False := by
  first
  | omega
  | rcases (show zd ≤ (19:ℤ) ∨ (20:ℤ) ≤ zd by omega) with split0|split0
    · rcases (show Vv ≤ (86:ℤ) ∨ (87:ℤ) ≤ Vv by omega) with split1|split1
      · rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split2|split2
        · rcases (show R ≤ (-154:ℤ) ∨ (-153:ℤ) ≤ R by omega) with split3|split3
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, split0, split1, split2, split3]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, split0, split1, split2, split3]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, split0, split1, split2]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, split0, split1]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, split0]

private theorem transportLeaf47 {a o g1 yd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : H = 512) (u6 : a = 0) (u7 : ep ≤ a + 2 * R) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g1 = H) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf48 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : H = 512) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : pb = 0) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf49 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf50 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf51 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : P = e2 + 2 * wp) (u7 : ep ≤ th - m) (u8 : fw = wp + (R - g1)) (u9 : g + zd ≤ wp) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : o = 2 * e2 + zz) (u13 : th = o + 2 * g) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf52 {a o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : H = 512) (u7 : a = 0) (u8 : fw = wp + (R - g1)) (u9 : g + zd = g1 + yd) (u10 : g + zd ≤ wp) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf53 {o g g1 zd wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 0) (u10 : o = 2 * e2 + zz) (u11 : wp = g + zd) (u12 : x = e2 + wp) (u13 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf54 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf55 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 0 ≤ m) (u4 : 0 ≤ zd) (u5 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  first
  | omega
  | rcases (show a ≤ (0:ℤ) ∨ (1:ℤ) ≤ a by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0]
    · rcases (show R ≤ (-1:ℤ) ∨ (0:ℤ) ≤ R by omega) with split1|split1
      · rcases (show e2 ≤ (0:ℤ) ∨ (1:ℤ) ≤ e2 by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1]

private theorem transportLeaf56 {a o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 1 ≤ a) (u2 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u3 : 2 * ep ≤ k) (u4 : P = e2 + 2 * wp) (u5 : fw = wp + (R - g1)) (u6 : g - R - pb ≤ P) (u7 : g1 = 0) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : pb = 0) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf57 {a h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 1 ≤ a) (u3 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : g - R - pb ≤ P) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf58 {a h o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 1 ≤ a) (u5 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf59 {a h o g1 P wp m yy zz e2 k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ h) (u3 : 0 ≤ m) (u4 : 1 ≤ a) (u5 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : x = e2 + wp) (u14 : yy ≤ 1) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf60 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 0 ≤ zd) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : a + h = 2 * o + yy) (u7 : chg = 0) (u8 : ep ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf61 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 0 ≤ m) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g + zd ≤ wp) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zd = 0) (u18 : zz = 0) : False := by
  first
  | omega
  | rcases (show a ≤ (0:ℤ) ∨ (1:ℤ) ≤ a by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0]
    · rcases (show R ≤ (-1:ℤ) ∨ (0:ℤ) ≤ R by omega) with split1|split1
      · rcases (show e2 ≤ (0:ℤ) ∨ (1:ℤ) ≤ e2 by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1]

private theorem transportLeaf62 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 1 ≤ a) (u2 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u3 : 2 * ep ≤ k) (u4 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u5 : H = 512) (u6 : P = e2 + 2 * wp) (u7 : Vv = kr - 2 * x) (u8 : az = 32 * rho) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = H) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : sc = k + R - g1) (u18 : th - m - a = 2 * R) (u19 : th = o + 2 * g) (u20 : wp = g + zd) (u21 : x = e2 + wp) (u22 : zd = 0) (u23 : zz = 1) : False := by
  first
  | omega
  | rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0]

private theorem transportLeaf63 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 1 ≤ a) (u3 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : Vv = kr - 2 * x) (u10 : az = 32 * rho) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = H) (u14 : k = 2 * kr) (u15 : loss = -(o + 2 * fw)) (u16 : loss ≤ 2 * m - th) (u17 : o = 2 * e2 + zz) (u18 : sc = k + R - g1) (u19 : th - m - a = 2 * R) (u20 : th = o + 2 * g) (u21 : wp = g + zd) (u22 : x = e2 + wp) (u23 : zd = 0) (u24 : zz = 1) : False := by
  first
  | omega
  | rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]

private theorem transportLeaf64 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 1 ≤ a) (u3 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 1) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : Vv = kr - 2 * x) (u10 : az = 32 * rho) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = H) (u14 : k = 2 * kr) (u15 : loss = -(o + 2 * fw)) (u16 : loss ≤ 2 * m - th) (u17 : o = 2 * e2 + zz) (u18 : sc = k + R - g1) (u19 : th - m - a = 2 * R) (u20 : th = o + 2 * g) (u21 : wp = g + zd) (u22 : x = e2 + wp) (u23 : zd = 0) (u24 : zz = 1) : False := by
  first
  | omega
  | rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]

private theorem transportLeaf65 {a h o g1 P wp m yy zz e2 k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ h) (u3 : 0 ≤ m) (u4 : 1 ≤ a) (u5 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : x = e2 + wp) (u14 : yy ≤ 1) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf66 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep ≤ k) (u6 : H = 512) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf67 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep ≤ k) (u7 : H = 512) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf68 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ m) (u1 : 0 ≤ zd) (u2 : 18 ≤ a + zz + 4 * sc) (u3 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (-27) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u4 : a = 1) (u5 : fw = wp + (R - g1)) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 0) (u8 : m + 4 ≤ 2 * th) (u9 : o = 2 * e2 + zz) (u10 : sc = k + R - g1) (u11 : th = o + 2 * g) (u12 : wp = g + zd) (u13 : x = e2 + wp) (u14 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf69 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (-27) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u3 : 2 * ep ≤ k) (u4 : ep ≤ th - m) (u5 : fw = wp + (R - g1)) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 2 * m - th) (u8 : m + 4 ≤ 2 * th) (u9 : o = 2 * e2 + zz) (u10 : th = o + 2 * g) (u11 : wp = g + zd) (u12 : x = e2 + wp) (u13 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf70 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ g) (u1 : 0 ≤ o) (u2 : 0 ≤ zd) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (-27) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : a = 1) (u6 : chg = 0) (u7 : fw = wp + (R - g1)) (u8 : g1 = chg) (u9 : loss = -(o + 2 * fw)) (u10 : m + 4 ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf71 {a h o g1 wp yy zz e2 k loss R fw x sc chg : ℤ} (u0 : 0 ≤ wp) (u1 : 18 ≤ a + zz + 4 * sc) (u2 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (-27) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u3 : 2 ≤ h) (u4 : a + h = 2 * o + yy) (u5 : a = 1) (u6 : fw = wp + (R - g1)) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 0) (u9 : o = 2 * e2 + zz) (u10 : sc = k + R - g1) (u11 : x = e2 + wp) (u12 : yy ≤ 1) (u13 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf72 {a h o g1 wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ wp) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (-27) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 ≤ h) (u6 : a + h = 2 * o + yy) (u7 : chg = 0) (u8 : ep ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g1 = chg) (u11 : loss = -(o + 2 * fw)) (u12 : m + 4 ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th ≤ 2 * m) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf73 {a h o g g1 P wp m yy zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ wp) (u2 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (-27) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u3 : 2 * ep ≤ k) (u4 : 2 ≤ h) (u5 : P = e2 + 2 * wp) (u6 : a + h = 2 * o + yy) (u7 : a = 1) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : m + 4 ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf74 {a h o g g1 P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ wp) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (-27) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 2 ≤ h) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : m + 4 ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf75 {a h o g g1 P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ wp) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (-27) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * pb - (th - ep - h) = 1) (u6 : 2 ≤ h) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : m + 4 ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf76 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (-27) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : fw = wp + (R - g1)) (u6 : g + zd ≤ wp) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 0) (u9 : m + 4 ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : th = o + 2 * g) (u12 : x = e2 + wp) (u13 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf77 {a h o g1 P wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ wp) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (-27) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 ≤ h) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : chg = 0) (u9 : ep ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g1 = chg) (u12 : loss = -(o + 2 * fw)) (u13 : m + 4 ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th ≤ 2 * m) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf78 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ P) (u1 : 0 ≤ wp) (u2 : 0 ≤ zd) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (-27) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 ≤ h) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g + zd ≤ wp) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : m + 4 ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf79 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ P) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (-27) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 ≤ h) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : m + 4 ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf80 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ zd) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (-27) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 ≤ h) (u6 : a + h = 2 * o + yy) (u7 : ep ≤ th - m) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : m + 4 ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf81 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H az rho : ℤ} (u0 : 0 ≤ zd) (u1 : 18 ≤ a + zz + 4 * sc) (u2 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (-27) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u3 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u4 : H = 512) (u5 : Vv = kr - 2 * x) (u6 : a = 1) (u7 : az = 32 * rho) (u8 : fw = wp + (R - g1)) (u9 : g1 = H) (u10 : k = 2 * kr) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : m + 4 ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : zz = 1) : False := by
  first
  | omega
  | rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0]

private theorem transportLeaf82 {a h o g1 P wp yy zz e2 k loss R fw x sc chg : ℤ} (u0 : 0 ≤ P) (u1 : 18 ≤ a + zz + 4 * sc) (u2 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (-27) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u3 : 2 ≤ h) (u4 : P = e2 + 2 * wp) (u5 : a + h = 2 * o + yy) (u6 : a = 1) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 0) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : x = e2 + wp) (u13 : yy ≤ 1) (u14 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf83 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ yd) (u2 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (-27) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u3 : 2 * ep ≤ k) (u4 : 2 ≤ h) (u5 : H = 512) (u6 : a + h = 2 * o + yy) (u7 : a = 1) (u8 : ep ≤ a + 2 * R) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf84 {a o g g1 yd zd P wp m zz e2 th k loss R fw x sc pb chg H : ℤ} (u0 : 0 ≤ P) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (-27) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : H = 512) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : g - R - pb ≤ P) (u9 : g1 + yd ≤ g + zd) (u10 : g1 = H) (u11 : loss = -(o + 2 * fw)) (u12 : o = 2 * e2 + zz) (u13 : pb = 0) (u14 : sc = k + R - g1) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : th ≤ 2 * m) (u18 : x = e2 + wp) (u19 : zd = 0) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf85 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ yd) (u2 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (-27) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u3 : 2 * ep ≤ k) (u4 : 2 * pb - (th - ep - h) = 0) (u5 : 2 ≤ h) (u6 : H = 512) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : a = 1) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m + 4 ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf86 {a h o g g1 yd zd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (-27) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 1) (u6 : 2 ≤ h) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 + yd ≤ g + zd) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zd = 0) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf87 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ P) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (-27) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 ≤ h) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g + zd ≤ wp) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : m + 4 ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf88 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ zd) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (-27) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 ≤ h) (u6 : a + h = 2 * o + yy) (u7 : ep ≤ th - m) (u8 : fw = wp + (R - g1)) (u9 : g + zd ≤ wp) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : m + 4 ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf89 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc chg H : ℤ} (u0 : 0 ≤ yd) (u1 : 0 ≤ zd) (u2 : 18 ≤ a + zz + 4 * sc) (u3 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (-27) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u4 : 2 ≤ h) (u5 : H = 512) (u6 : a + h = 2 * o + yy) (u7 : a = 1) (u8 : fw = wp + (R - g1)) (u9 : g + zd = g1 + yd) (u10 : g + zd ≤ wp) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : m + 4 ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf90 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep - 2 ≤ k) (u5 : fw = wp + (R - g1)) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 2) (u8 : m ≤ 2 * th) (u9 : o = 2 * e2 + zz) (u10 : th = o + 2 * g) (u11 : wp = g + zd) (u12 : x = e2 + wp) (u13 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf91 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u3 : 2 * ep - 2 ≤ k) (u4 : ep ≤ th - m) (u5 : fw = wp + (R - g1)) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 2 * m - th + 2) (u8 : m ≤ 2 * th) (u9 : o = 2 * e2 + zz) (u10 : th = o + 2 * g) (u11 : wp = g + zd) (u12 : x = e2 + wp) (u13 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf92 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ g) (u3 : 0 ≤ zd) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g1 = 0) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th + 2) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : th - m - 1 - a = 2 * R) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  first
  | omega
  | rcases (show e2 ≤ (0:ℤ) ∨ (1:ℤ) ≤ e2 by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0]

private theorem transportLeaf93 {o g1 P wp m zz e2 k loss R fw x ep chg : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ m) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2) (u10 : o = 2 * e2 + zz) (u11 : x = e2 + wp) (u12 : zz = 0) : False := by
  first
  | omega
  | rcases (show wp ≤ (0:ℤ) ∨ (1:ℤ) ≤ wp by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, split0]

private theorem transportLeaf94 {a h o g1 P wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ wp) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : ep - 1 ≤ a + 2 * R) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : th ≤ 2 * m) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 0) : False := by
  first
  | omega
  | rcases (show h ≤ (-1:ℤ) ∨ (0:ℤ) ≤ h by omega) with split0|split0
    · rcases (show wp ≤ (0:ℤ) ∨ (1:ℤ) ≤ wp by omega) with split1|split1
      · rcases (show R ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ R by omega) with split2|split2
        · rcases (show P ≤ (0:ℤ) ∨ (1:ℤ) ≤ P by omega) with split3|split3
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0, split1, split2, split3]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0, split1, split2, split3]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0, split1, split2]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0, split1]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0]

private theorem transportLeaf95 {a o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 0 ≤ m) (u3 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep - 2 ≤ k) (u5 : P = e2 + 2 * wp) (u6 : fw = wp + (R - g1)) (u7 : g - 1 - R - pb ≤ P) (u8 : g1 = 0) (u9 : loss = -(o + 2 * fw)) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : pb = 0) (u13 : th - m - 1 - a = 2 * R) (u14 : th = o + 2 * g) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  first
  | omega
  | rcases (show R ≤ (-1:ℤ) ∨ (0:ℤ) ≤ R by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, split0]

private theorem transportLeaf96 {a h o g g1 P wp m yy zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ m) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 0) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th - m - 1 - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  first
  | omega
  | rcases (show wp ≤ (0:ℤ) ∨ (1:ℤ) ≤ wp by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]

private theorem transportLeaf97 {a h o g g1 P wp m yy zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ g) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 1) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : th - m - 1 - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  first
  | omega
  | rcases (show fw ≤ (0:ℤ) ∨ (1:ℤ) ≤ fw by omega) with split0|split0
    · rcases (show x ≤ (0:ℤ) ∨ (1:ℤ) ≤ x by omega) with split1|split1
      · rcases (show pb ≤ (0:ℤ) ∨ (1:ℤ) ≤ pb by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]

private theorem transportLeaf98 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep - 2 ≤ k) (u5 : fw = wp + (R - g1)) (u6 : g + zd ≤ wp) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2) (u9 : m ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : th = o + 2 * g) (u12 : x = e2 + wp) (u13 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf99 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u3 : 2 * ep - 2 ≤ k) (u4 : ep ≤ th - m) (u5 : fw = wp + (R - g1)) (u6 : g + zd ≤ wp) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th + 2) (u9 : m ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : th = o + 2 * g) (u12 : x = e2 + wp) (u13 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf100 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ g) (u3 : 0 ≤ zd) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g + zd ≤ wp) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th + 2) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : th - m - 1 - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  first
  | omega
  | rcases (show e2 ≤ (0:ℤ) ∨ (1:ℤ) ≤ e2 by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0]

private theorem transportLeaf101 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ g) (u3 : 0 ≤ m) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * m ≤ th) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : yy ≤ 1) (u16 : zd = 0) (u17 : zz = 1) : False := by
  first
  | omega
  | rcases (show x ≤ (-1:ℤ) ∨ (0:ℤ) ≤ x by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0]

private theorem transportLeaf102 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ g) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : a + h = 2 * o + yy) (u6 : ep ≤ th - m) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th + 2) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th = o + 2 * g) (u13 : th ≤ 2 * m) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zd = 0) (u18 : zz = 1) : False := by
  first
  | omega
  | rcases (show x ≤ (-1:ℤ) ∨ (0:ℤ) ≤ x by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0]

private theorem transportLeaf103 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az rho : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u3 : 2 * ep - 2 ≤ k) (u4 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u5 : H = 512) (u6 : P = e2 + 2 * wp) (u7 : Vv = kr - 2 * x) (u8 : az = 32 * rho) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 = H) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : sc = k + R - g1) (u18 : th - m - 1 - a = 2 * R) (u19 : th = o + 2 * g) (u20 : wp = g + zd) (u21 : x = e2 + wp) (u22 : zd = 0) (u23 : zz = 1) : False := by
  first
  | omega
  | rcases (show rho ≤ (4:ℤ) ∨ (5:ℤ) ≤ rho by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0]
    · rcases (show kr ≤ (331:ℤ) ∨ (332:ℤ) ≤ kr by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1]
      · rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split2|split2
        · rcases (show x ≤ (178:ℤ) ∨ (179:ℤ) ≤ x by omega) with split3|split3
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2, split3]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0, split1, split2]

private theorem transportLeaf104 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az rho : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ a) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * pb - (th - ep - h - 1) = 0) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : Vv = kr - 2 * x) (u10 : az = 32 * rho) (u11 : fw = wp + (R - g1)) (u12 : g - 1 - R - pb ≤ P) (u13 : g1 = H) (u14 : k = 2 * kr) (u15 : loss = -(o + 2 * fw)) (u16 : loss ≤ 2 * m - th + 2) (u17 : o = 2 * e2 + zz) (u18 : sc = k + R - g1) (u19 : th - m - 1 - a = 2 * R) (u20 : th = o + 2 * g) (u21 : wp = g + zd) (u22 : x = e2 + wp) (u23 : zd = 0) (u24 : zz = 1) : False := by
  first
  | omega
  | rcases (show rho ≤ (4:ℤ) ∨ (5:ℤ) ≤ rho by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]
    · rcases (show kr ≤ (331:ℤ) ∨ (332:ℤ) ≤ kr by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1]
      · rcases (show g ≤ (0:ℤ) ∨ (1:ℤ) ≤ g by omega) with split2|split2
        · rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split3|split3
          · rcases (show x ≤ (178:ℤ) ∨ (179:ℤ) ≤ x by omega) with split4|split4
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3]
        · rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split3|split3
          · rcases (show x ≤ (178:ℤ) ∨ (179:ℤ) ≤ x by omega) with split4|split4
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4]
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3]

private theorem transportLeaf105 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az rho : ℤ} (u0 : -1 ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ a) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * pb - (th - ep - h - 1) = 1) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : Vv = kr - 2 * x) (u10 : az = 32 * rho) (u11 : fw = wp + (R - g1)) (u12 : g - 1 - R - pb ≤ P) (u13 : g1 = H) (u14 : k = 2 * kr) (u15 : loss = -(o + 2 * fw)) (u16 : loss ≤ 2 * m - th + 2) (u17 : o = 2 * e2 + zz) (u18 : sc = k + R - g1) (u19 : th - m - 1 - a = 2 * R) (u20 : th = o + 2 * g) (u21 : wp = g + zd) (u22 : x = e2 + wp) (u23 : zd = 0) (u24 : zz = 1) : False := by
  first
  | omega
  | rcases (show rho ≤ (4:ℤ) ∨ (5:ℤ) ≤ rho by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]
    · rcases (show kr ≤ (331:ℤ) ∨ (332:ℤ) ≤ kr by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1]
      · rcases (show pb ≤ (-26:ℤ) ∨ (-25:ℤ) ≤ pb by omega) with split2|split2
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2]
        · rcases (show h ≤ (75:ℤ) ∨ (76:ℤ) ≤ h by omega) with split3|split3
          · rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split4|split4
            · rcases (show x ≤ (178:ℤ) ∨ (179:ℤ) ≤ x by omega) with split5|split5
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5]
            · rcases (show pb ≤ (0:ℤ) ∨ (1:ℤ) ≤ pb by omega) with split5|split5
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5]
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3, split4, split5]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3]

private theorem transportLeaf106 {o g1 yd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ m) (u3 : 0 ≤ yd) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : H = 512) (u7 : fw = wp + (R - g1)) (u8 : g1 = H) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2) (u11 : o = 2 * e2 + zz) (u12 : wp = g1 + yd) (u13 : x = e2 + wp) (u14 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf107 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : H = 512) (u7 : a + h = 2 * o + yy) (u8 : ep - 1 ≤ a + 2 * R) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : o = 2 * e2 + zz) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf108 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : H = 512) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 = H) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : pb = 0) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf109 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 0) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf110 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 1) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf111 {o g g1 yd zd wp m zz e2 k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ m) (u3 : 0 ≤ yd) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * ep - 2 ≤ k) (u6 : H = 512) (u7 : fw = wp + (R - g1)) (u8 : g + zd = g1 + yd) (u9 : g + zd ≤ wp) (u10 : g1 = H) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2) (u13 : o = 2 * e2 + zz) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf112 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep - 2 ≤ k) (u7 : H = 512) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 = H) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th + 2) (u16 : o = 2 * e2 + zz) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf113 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep - 2 ≤ k) (u7 : H = 512) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf114 {a h o g1 P wp m yy zz e2 k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ m) (u5 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep - 2 ≤ k) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2) (u12 : o = 2 * e2 + zz) (u13 : x = e2 + wp) (u14 : yy ≤ 1) (u15 : zz = 0) : False := by
  first
  | omega
  | rcases (show wp ≤ (0:ℤ) ∨ (1:ℤ) ≤ wp by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, split0]

private theorem transportLeaf115 {a h o g1 P wp m yy zz e2 th k loss R fw x ep chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep - 2 ≤ k) (u5 : P = e2 + 2 * wp) (u6 : a + h = 2 * o + yy) (u7 : ep - 1 ≤ a + 2 * R) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th + 2) (u13 : o = 2 * e2 + zz) (u14 : th ≤ 2 * m) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 0) : False := by
  first
  | omega
  | rcases (show wp ≤ (0:ℤ) ∨ (1:ℤ) ≤ wp by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, split0]

private theorem transportLeaf116 {a o g g1 P wp m zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u3 : 2 * ep - 2 ≤ k) (u4 : P = e2 + 2 * wp) (u5 : fw = wp + (R - g1)) (u6 : g - 1 - R - pb ≤ P) (u7 : g1 = 0) (u8 : loss = -(o + 2 * fw)) (u9 : m ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : pb = 0) (u12 : th - m - 1 - a = 2 * R) (u13 : th = o + 2 * g) (u14 : th ≤ 2 * m) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  first
  | omega
  | rcases (show R ≤ (-1:ℤ) ∨ (0:ℤ) ≤ R by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, split0]

private theorem transportLeaf117 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x ep pb chg : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ th - ep - h - 1) (u4 : 0 ≤ yd) (u5 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep - 2 ≤ k) (u7 : 2 * pb - (th - ep - h - 1) = 1) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : th - m - 1 - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  first
  | omega
  | rcases (show pb ≤ (0:ℤ) ∨ (1:ℤ) ≤ pb by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]

private theorem transportLeaf118 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u3 : 2 * ep - 2 ≤ k) (u4 : 2 * m ≤ th) (u5 : fw = wp + (R - g1)) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 2) (u8 : o = 2 * e2 + zz) (u9 : th = o + 2 * g) (u10 : wp = g + zd) (u11 : x = e2 + wp) (u12 : zd = 0) (u13 : zz = 1) : False := by
  first
  | omega
  | rcases (show x ≤ (-1:ℤ) ∨ (0:ℤ) ≤ x by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0]

private theorem transportLeaf119 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u3 : 2 * ep - 2 ≤ k) (u4 : ep ≤ th - m) (u5 : fw = wp + (R - g1)) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 2 * m - th + 2) (u8 : o = 2 * e2 + zz) (u9 : th = o + 2 * g) (u10 : th ≤ 2 * m) (u11 : wp = g + zd) (u12 : x = e2 + wp) (u13 : zz = 1) : False := by
  first
  | omega
  | rcases (show x ≤ (-1:ℤ) ∨ (0:ℤ) ≤ x by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, split0]

private theorem transportLeaf120 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az rho : ℤ} (u0 : -1 ≤ h) (u1 : -11 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ a) (u4 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u5 : 2 * pb - (th - ep - h - 1) = 0) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : Vv = kr - 2 * x) (u10 : az = 32 * rho) (u11 : fw = wp + (R - g1)) (u12 : g - 1 - R - pb ≤ P) (u13 : g1 = H) (u14 : k = 2 * kr) (u15 : loss = -(o + 2 * fw)) (u16 : loss ≤ 2 * m - th + 2) (u17 : o = 2 * e2 + zz) (u18 : sc = k + R - g1) (u19 : th - m - 1 - a = 2 * R) (u20 : th = o + 2 * g) (u21 : wp = g + zd) (u22 : x = e2 + wp) (u23 : zd = 0) (u24 : zz = 1) : False := by
  first
  | omega
  | rcases (show rho ≤ (4:ℤ) ∨ (5:ℤ) ≤ rho by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]
    · rcases (show kr ≤ (331:ℤ) ∨ (332:ℤ) ≤ kr by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1]
      · rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split2|split2
        · rcases (show x ≤ (178:ℤ) ∨ (179:ℤ) ≤ x by omega) with split3|split3
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2]

private theorem transportLeaf121 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az rho : ℤ} (u0 : -1 ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u4 : 2 * ep - 2 ≤ k) (u5 : 2 * pb - (th - ep - h - 1) = 1) (u6 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (u7 : H = 512) (u8 : P = e2 + 2 * wp) (u9 : Vv = kr - 2 * x) (u10 : az = 32 * rho) (u11 : fw = wp + (R - g1)) (u12 : g - 1 - R - pb ≤ P) (u13 : g1 = H) (u14 : k = 2 * kr) (u15 : loss = -(o + 2 * fw)) (u16 : loss ≤ 2 * m - th + 2) (u17 : o = 2 * e2 + zz) (u18 : sc = k + R - g1) (u19 : th - m - 1 - a = 2 * R) (u20 : th = o + 2 * g) (u21 : wp = g + zd) (u22 : x = e2 + wp) (u23 : zd = 0) (u24 : zz = 1) : False := by
  first
  | omega
  | rcases (show rho ≤ (4:ℤ) ∨ (5:ℤ) ≤ rho by omega) with split0|split0
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0]
    · rcases (show kr ≤ (331:ℤ) ∨ (332:ℤ) ≤ kr by omega) with split1|split1
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1]
      · rcases (show rho ≤ (5:ℤ) ∨ (6:ℤ) ≤ rho by omega) with split2|split2
        · rcases (show x ≤ (178:ℤ) ∨ (179:ℤ) ≤ x by omega) with split3|split3
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3]
        · rcases (show pb ≤ (0:ℤ) ∨ (1:ℤ) ≤ pb by omega) with split3|split3
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, split0, split1, split2, split3]

private theorem transportLeaf122 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H : ℤ} (u0 : -1 ≤ h) (u1 : -1 ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R)) (u6 : 2 * ep - 2 ≤ k) (u7 : H = 512) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 = H) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem lossIFixed9R21_exterior_int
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
    (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 0 ∧ zz = 1) ∨ (g1 = H ∧ zd = 0 ∧ zz = 0) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 0)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) (rho dn blocks : ℤ) (hfixed : H = 512) (haz : az = 32 * rho) (hden : zd = 512 * dn) (hch : chg = 1024 * blocks) (hpar : g1 = chg ∨ g1 = chg + H) (noDen : zd = 0) (noCharge : chg = 0) :
    48 * (g1 - R) ≤ 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) := by
  by_contra! bad
  have badI : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 1 ≤ 48 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩ | ⟨hg1c3x0,hg1c3x1,hg1c3x2⟩
  · rcases hpar with hpar0x0 | hpar1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf0 hep0 hm ho hwp badI hdl hpeq hloss hsc0x1 hsf hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf1 hep0 hh ho hwp badI hdl hff hpe0x1 hpe0x0 hpeq hg1c0x0 hloss hsc1x1 hsf hDeq hyy1 hg1c0x1
          · exact transportLeaf2 hep0 hg hh ho hzd badI hdl hff hpeq hg1c0x0 hloss hmcap hsf hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf0 hep0 hm ho hwp badI hdl hpeq hloss hsc0x1 hsf hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf1 hep0 hh ho hwp badI hdl hff hpe0x1 hpe0x0 hpeq hg1c0x0 hloss hsc1x1 hsf hDeq hyy1 hg1c0x1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf3 hep0 ha badI hdl hcf hpeq hmp hg1c0x0 hloss hsc1x1 hmcap hsf hpb0x1 hpe1x0 hwr hDeq hg1c0x1
            · exact transportLeaf4 hep0 hh ho hpb1x0 hwp badI hdl hpb1x1 hcf hpeq hmp hg1c0x0 hloss hsc1x1 hsf hwr hDeq hg1c0x1
            · exact transportLeaf5 hep0 hh ho hyd badI hdl hpb2x1 hcf hpeq hmp hg1c0x0 hloss hsc1x1 hmcap hsf hwr hcr1x0 hDeq hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf6 hep0 hP hm ho badI hdl hcf hpeq hloss hsc0x1 hsf hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf7 hep0 hP hh ho badI hdl hcf hff hpe0x1 hpe0x0 hpeq hg1c0x0 hloss hsc1x1 hsf hDeq hyy1 hg1c0x1
          · exact transportLeaf8 hep0 hh ho hyd badI hdl hff hpeq hcr2x0 hcr2x1 hg1c0x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 noDen hg1c0x1
    · exact transportLeaf9 hchg hfixed hg1c0x0 hpar1x0
  · rcases hpar with hpar0x0 | hpar1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf10 hep0 hg hm ho badI hdl hratio hVeq hpeq hdeq hloss hsc0x1 hsf hSeq hcr0x0 hDeq noDen hg1c1x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf11 hep0 badI hdl hpe0x0 hpeq hloss hsc1x1 hsf hwr hsc1x0 hcr0x0 hDeq noDen hg1c1x1
          · exact transportLeaf12 hep0 hg hh badI hdl hratio hVeq hff haz hpeq hg1c1x0 hdeq hloss hmcap hsf hSeq hpe1x0 hwr hsc1x0 hcr0x0 hDeq hyy1 noDen hg1c1x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf13 hep0 hm ho hyd badI hdl hratio hVeq hpeq hg1c1x0 hdeq hloss hsc0x1 hsf hSeq hcr1x0 hDeq noDen hg1c1x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf14 hep0 hg1_0 hh ho hyd badI hdl hratio hVeq hff hpe0x1 hpe0x0 hpeq hdeq hloss hsf hSeq hwr hsc1x0 hcr1x0 hDeq hyy1 noDen hg1c1x1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf15 hep0 ha badI hdl hcf hpeq hmp hcr1x1 hg1c1x0 hloss hsf hpb0x1 hpe1x0 hwr hsc1x0 hcr1x0 hDeq noDen hg1c1x1
            · exact transportLeaf16 hep0 hh ho hpb1x0 hyy0 badI hdl hpb1x1 hcf hff hpeq hmp hg1c1x0 hloss hsf hpe1x0 hwr hsc1x0 hDeq hg1c1x1
            · exact transportLeaf17 hep0 hh ho hpb2x0 hyy0 badI hdl hpb2x1 hcf hff hpeq hmp hg1c1x0 hloss hsf hpe1x0 hwr hsc1x0 hDeq hg1c1x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf18 hep0 hm badI hdl hsc0x0 hratio hVeq hpeq hcr2x1 hdeq hloss hsc0x1 hsf hSeq hwr hDeq noDen hg1c1x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf19 hep0 hzd badI hdl hpe0x0 hpeq hcr2x1 hloss hsc1x1 hsf hwr hsc1x0 hDeq hg1c1x1
          · exact transportLeaf20 hep0 hg hh badI hdl hratio hVeq hff haz hpeq hcr2x1 hg1c1x0 hdeq hloss hmcap hsf hSeq hpe1x0 hwr hsc1x0 hDeq hyy1 noDen hg1c1x1
    · exact transportLeaf9 hchg hfixed hg1c1x0 hpar1x0
  · rcases hpar with hpar0x0 | hpar1x0
    · exact transportLeaf21 hfixed noCharge hg1c2x0 hpar0x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf22 hep0 hg hm ho hzd badI hdl hpeq hloss hsc0x1 hsf hcr0x0 hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf23 hep0 hzd badI hdl hpe0x0 hpeq hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf24 hep0 ha hzd badI hdl hratio hfixed hcf hVeq haz hpeq hmp hg1c2x0 hdeq hloss hsc1x1 hmcap hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
            · exact transportLeaf25 hep0 ha hh hzd badI hdl hpb1x1 hratio hfixed hcf hVeq haz hpeq hmp hg1c2x0 hdeq hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
            · exact transportLeaf26 hep0 ha hh hpb2x0 hzd badI hdl hpb2x1 hratio hfixed hcf hVeq haz hpeq hmp hg1c2x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf27 hep0 hm ho hyd badI hdl hfixed hpeq hg1c2x0 hloss hsc0x1 hsf hcr1x0 hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf28 hep0 hh ho hyd badI hdl hfixed hff hpe0x1 hpeq hg1c2x0 hloss hsc1x1 hmcap hsf hcr1x0 hDeq hyy1 hg1c2x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf29 hep0 hh ho hyd badI hdl hfixed hcf hff hpeq hmp hg1c2x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf30 hep0 hh ho hyd badI hdl hpb1x1 hfixed hcf hff hpeq hmp hg1c2x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
            · exact transportLeaf31 hep0 hh ho hyd badI hdl hpb2x1 hfixed hcf hff hpeq hmp hg1c2x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf6 hep0 hP hm ho badI hdl hcf hpeq hloss hsc0x1 hsf hDeq hg1c2x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf32 hep0 hg ho hzd badI hdl hpe0x0 hpeq hcr2x1 hloss hsc1x1 hsf hwr hDeq hg1c2x2
          · exact transportLeaf33 hep0 hh ho hyd hzd badI hdl hfixed hff hpeq hcr2x0 hcr2x1 hg1c2x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c2x2
  · exact transportLeaf34 hg1c3x0 hfixed noCharge hchgLo

private theorem lossIFixed9R21_high_int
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
    (hres : 0 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) (rho dn blocks : ℤ) (hfixed : H = 512) (haz : az = 32 * rho) (hden : zd = 512 * dn) (hch : chg = 1024 * blocks) (hpar : g1 = chg ∨ g1 = chg + H) (noDen : zd = 0) (noCharge : chg = 0) :
    48 * (g1 - R) ≤ 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz := by
  by_contra! bad
  have badI : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hpar with hpar0x0 | hpar1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf35 hep0 hm ho hwp badI hdl hpeq hloss hsc0x1 hsf hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf36 hep0 hh ho hwp badI hdl hff hpe0x1 hpe0x0 hpeq hg1c0x0 hloss hsc1x1 hsf hDeq hyy1 hg1c0x1
          · exact transportLeaf37 hep0 ho hwp hzd badI hdl ha hpeq hg1c0x0 hloss hmcap hsf hpe1x0 hwr hcr0x0 hDeq hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf35 hep0 hm ho hwp badI hdl hpeq hloss hsc0x1 hsf hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf36 hep0 hh ho hwp badI hdl hff hpe0x1 hpe0x0 hpeq hg1c0x0 hloss hsc1x1 hsf hDeq hyy1 hg1c0x1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf38 hep0 ho hwp badI hdl hcf ha hpeq hmp hg1c0x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hDeq hg1c0x1
            · exact transportLeaf39 hep0 hh ho hwp badI hdl hpb1x1 hcf ha hpeq hmp hg1c0x0 hloss hmcap hsf hpe1x0 hwr hDeq hg1c0x1
            · exact transportLeaf40 hep0 hh ho hwp badI hdl hpb2x1 hcf ha hpeq hmp hg1c0x0 hloss hmcap hsf hpe1x0 hwr hDeq hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf41 hep0 hP hm ho badI hdl hcf hpeq hloss hsc0x1 hsf hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf42 hep0 hP hh ho badI hdl hcf hff hpe0x1 hpe0x0 hpeq hg1c0x0 hloss hsc1x1 hsf hDeq hyy1 hg1c0x1
          · exact transportLeaf43 hep0 hzd badI hdl ha hpeq hcr2x1 hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hg1c0x1
    · exact transportLeaf9 hchg hfixed hg1c0x0 hpar1x0
  · rcases hpar with hpar0x0 | hpar1x0
    · exact transportLeaf21 hfixed noCharge hg1c1x0 hpar0x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf44 hep0 hP hm ho badI hdl hcf hpeq hloss hsc0x1 hsf hDeq hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf45 hep0 hP ho hzd badI hdl hcf hpe0x0 hpeq hloss hsc1x1 hsf hwr hcr0x0 hDeq hg1c1x2
          · exact transportLeaf46 hep0 hzd badI hdl hratio hfixed hVeq ha haz hpeq hg1c1x0 hdeq hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf44 hep0 hP hm ho badI hdl hcf hpeq hloss hsc0x1 hsf hDeq hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf47 hep0 ho hyd badI hdl hfixed ha hpe0x1 hpe0x0 hpeq hg1c1x0 hloss hsc1x1 hsf hcr1x0 hDeq hg1c1x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf48 hep0 hh ho hyd badI hdl hfixed hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
            · exact transportLeaf49 hep0 hh ho hyd badI hdl hpb1x1 hfixed hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
            · exact transportLeaf50 hep0 hh ho hyd badI hdl hpb2x1 hfixed hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf44 hep0 hP hm ho badI hdl hcf hpeq hloss hsc0x1 hsf hDeq hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf51 hep0 hP ho hzd badI hdl hcf hpe0x0 hpeq hcr2x1 hloss hsc1x1 hsf hwr hDeq hg1c1x2
          · exact transportLeaf52 hep0 ho hyd hzd badI hdl hfixed ha hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hmcap hsf hpe1x0 hwr hDeq hg1c1x2
  · exact transportLeaf34 hg1c2x0 hfixed noCharge hchgLo

private theorem lossIFixed9R21_exception_int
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
    (hres : 0 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) (rho dn blocks : ℤ) (hfixed : H = 512) (haz : az = 32 * rho) (hden : zd = 512 * dn) (hch : chg = 1024 * blocks) (hpar : g1 = chg ∨ g1 = chg + H) (noDen : zd = 0) (noCharge : chg = 0) :
    48 * (g1 - R) ≤ 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz := by
  by_contra! bad
  have badI : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (0) + 28 * zz + 1 ≤ 48 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hpar with hpar0x0 | hpar1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf53 hep0 hg hm ho hzd badI hdl hpeq hloss hsc0x1 hsf hcr0x0 hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf54 hep0 hg hh ho hzd badI hdl hff hpe0x1 hpe0x0 hpeq hg1c0x0 hloss hsc1x1 hsf hcr0x0 hDeq hyy1 hg1c0x1
          · exact transportLeaf55 hep0 hg hh hm hzd badI hdl hff hpeq hg1c0x0 hloss hmcap hsf hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf35 hep0 hm ho hwp badI hdl hpeq hloss hsc0x1 hsf hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf36 hep0 hh ho hwp badI hdl hff hpe0x1 hpe0x0 hpeq hg1c0x0 hloss hsc1x1 hsf hDeq hyy1 hg1c0x1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf56 hep0 ha badI hdl hcf hpeq hmp hg1c0x0 hloss hsc1x1 hmcap hsf hpb0x1 hpe1x0 hwr hDeq hg1c0x1
            · exact transportLeaf57 hep0 hh ha badI hdl hpb1x1 hcf hpeq hmp hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hg1c0x1
            · exact transportLeaf58 hep0 hg hh ho ha badI hdl hpb2x1 hcf hpeq hmp hg1c0x0 hloss hsc1x1 hsf hpe1x0 hwr hDeq hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf59 hep0 hP hh hm ha badI hdl hcf hff hpeq hloss hsc0x1 hsf hDeq hyy1 hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf60 hep0 hg hh hzd badI hdl hff noCharge hpe0x1 hpeq hcr2x1 hpar0x0 hloss hsc1x1 hmcap hsf hwr hDeq hyy1 hg1c0x1
          · exact transportLeaf61 hep0 hg hh hm badI hdl hff hpeq hcr2x1 hg1c0x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 noDen hg1c0x1
    · exact transportLeaf9 hchg hfixed hg1c0x0 hpar1x0
  · rcases hpar with hpar0x0 | hpar1x0
    · exact transportLeaf21 hfixed noCharge hg1c1x0 hpar0x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf44 hep0 hP hm ho badI hdl hcf hpeq hloss hsc0x1 hsf hDeq hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf45 hep0 hP ho hzd badI hdl hcf hpe0x0 hpeq hloss hsc1x1 hsf hwr hcr0x0 hDeq hg1c1x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf62 hep0 ha badI hdl hratio hfixed hcf hVeq haz hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq noDen hg1c1x2
            · exact transportLeaf63 hep0 hh ha badI hdl hpb1x1 hratio hfixed hcf hVeq haz hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq noDen hg1c1x2
            · exact transportLeaf64 hep0 hh ha badI hdl hpb2x1 hratio hfixed hcf hVeq haz hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq noDen hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf65 hep0 hP hh hm ha badI hdl hcf hff hpeq hloss hsc0x1 hsf hDeq hyy1 hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf66 hep0 hh ho hyd badI hdl hfixed hff hpe0x1 hpe0x0 hpeq hg1c1x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c1x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf48 hep0 hh ho hyd badI hdl hfixed hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
            · exact transportLeaf49 hep0 hh ho hyd badI hdl hpb1x1 hfixed hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
            · exact transportLeaf50 hep0 hh ho hyd badI hdl hpb2x1 hfixed hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf65 hep0 hP hh hm ha badI hdl hcf hff hpeq hloss hsc0x1 hsf hDeq hyy1 hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf51 hep0 hP ho hzd badI hdl hcf hpe0x0 hpeq hcr2x1 hloss hsc1x1 hsf hwr hDeq hg1c1x2
          · exact transportLeaf67 hep0 hh ho hyd hzd badI hdl hfixed hff hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c1x2
  · exact transportLeaf34 hg1c2x0 hfixed noCharge hchgLo

private theorem lossIFixed9R21_three_int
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
    (hres : 18 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) (rho dn blocks : ℤ) (hfixed : H = 512) (haz : az = 32 * rho) (hden : zd = 512 * dn) (hch : chg = 1024 * blocks) (hpar : g1 = chg ∨ g1 = chg + H) (noDen : zd = 0) (noCharge : chg = 0) :
    48 * (g1 - R) ≤ 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (-27) + 28 * zz := by
  by_contra! bad
  have badI : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (-27) + 28 * zz + 1 ≤ 48 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hpar with hpar0x0 | hpar1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf68 hm hzd hres badI ha hpeq hloss hsc0x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf69 hep0 hzd badI hdl hpe0x0 hpeq hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c0x1
          · exact transportLeaf70 hg ho hzd hres badI ha noCharge hpeq hpar0x0 hloss hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf71 hwp hres badI hh hff ha hpeq hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf72 hep0 ho hwp hres badI hh hff noCharge hpe0x1 hpeq hpar0x0 hloss hmcap hsf hSeq hsc1x0 hDeq hyy1 hg1c0x1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf73 hep0 hwp badI hdl hh hcf hff ha hpeq hmp hg1c0x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hDeq hyy1 hg1c0x1
            · exact transportLeaf74 hep0 ho hwp hres badI hpb1x1 hh hcf hff hpeq hmp hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c0x1
            · exact transportLeaf75 hep0 ho hwp hres badI hpb2x1 hh hcf hff hpeq hmp hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf76 hep0 hm hzd badI hdl hpeq hcr2x1 hloss hsc0x1 hmcap hsf hwr hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf77 hep0 hP hwp hres badI hh hcf hff noCharge hpe0x1 hpeq hpar0x0 hloss hmcap hsf hSeq hsc1x0 hDeq hyy1 hg1c0x1
          · exact transportLeaf78 hP hwp hzd hres badI hh hcf hff hpeq hcr2x1 hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c0x1
    · exact transportLeaf9 hchg hfixed hg1c0x0 hpar1x0
  · rcases hpar with hpar0x0 | hpar1x0
    · exact transportLeaf21 hfixed noCharge hg1c1x0 hpar0x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf79 hP hm hzd hres badI hh hcf hff hpeq hloss hsc0x1 hmcap hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf80 hep0 hg hzd hres badI hh hff hpe0x0 hpeq hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf81 hzd hres badI hratio hfixed hVeq ha haz hpeq hg1c1x0 hdeq hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf82 hP hres badI hh hcf hff ha hpeq hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf83 hep0 hyd badI hdl hh hfixed hff ha hpe0x1 hpe0x0 hpeq hg1c1x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c1x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf84 hP ho hyd hres badI hfixed hcf hpeq hmp hcr1x1 hg1c1x0 hloss hsf hpb0x1 hSeq hpe1x0 hwr hsc1x0 hDeq noDen hg1c1x2
            · exact transportLeaf85 hep0 hyd badI hdl hpb1x1 hh hfixed hcf hff ha hpeq hmp hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
            · exact transportLeaf86 hep0 ho hyd badI hdl hpb2x1 hh hfixed hcf hff hpeq hmp hcr1x1 hg1c1x0 hloss hsf hpe1x0 hwr hcr1x0 hDeq hyy1 noDen hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf87 hP hm hzd hres badI hh hcf hff hpeq hcr2x1 hloss hsc0x1 hmcap hsf hSeq hwr hDeq hyy1 hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf88 hep0 hg hzd hres badI hh hff hpe0x0 hpeq hcr2x1 hloss hsc1x1 hmcap hsf hSeq hwr hDeq hyy1 hg1c1x2
          · exact transportLeaf89 hyd hzd hres badI hh hfixed hff ha hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c1x2
  · exact transportLeaf34 hg1c2x0 hfixed noCharge hchgLo

private theorem lossIFixed9R21_one_int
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
    (hres : -10 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) (rho dn blocks : ℤ) (hfixed : H = 512) (haz : az = 32 * rho) (hden : zd = 512 * dn) (hch : chg = 1024 * blocks) (hpar : g1 = chg ∨ g1 = chg + H) (noDen : zd = 0) (noCharge : chg = 0) :
    48 * (g1 - R) ≤ 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz := by
  by_contra! bad
  have badI : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hpar with hpar0x0 | hpar1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf90 hep0 hm hzd badI hdl hpeq hloss hsc0x1 hmcap hsf hwr hcr0x0 hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf91 hep0 hzd badI hdl hpe0x0 hpeq hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c0x1
          · exact transportLeaf92 hh hep0 hg hzd badI hdl hff hpeq hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf93 ho hep0 hP hm badI hdl hcf hpeq hloss hsc0x1 hsf hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf94 hh hep0 hP hwp badI hdl hcf hff hpe0x1 hpe0x0 hpeq hg1c0x0 hloss hsf hsc1x0 hDeq hyy1 hg1c0x1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf95 hep0 ha hm badI hdl hcf hpeq hmp hg1c0x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hDeq hg1c0x1
            · exact transportLeaf96 hh hep0 hP hm badI hdl hpb1x1 hcf hff hpeq hmp hg1c0x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
            · exact transportLeaf97 hh hep0 hP hg badI hdl hpb2x1 hcf hff hpeq hmp hg1c0x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf98 hep0 hm hzd badI hdl hpeq hcr2x1 hloss hsc0x1 hmcap hsf hwr hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf99 hep0 hzd badI hdl hpe0x0 hpeq hcr2x1 hloss hsc1x1 hmcap hsf hwr hDeq hg1c0x1
          · exact transportLeaf100 hh hep0 hg hzd badI hdl hff hpeq hcr2x1 hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
    · exact transportLeaf9 hchg hfixed hg1c0x0 hpar1x0
  · rcases hpar with hpar0x0 | hpar1x0
    · exact transportLeaf21 hfixed noCharge hg1c1x0 hpar0x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf101 hh hres hg hm badI hsc0x0 hff hpeq hloss hsc0x1 hsf hSeq hwr hcr0x0 hDeq hyy1 noDen hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf102 hh hres hep0 hg badI hff hpe0x0 hpeq hloss hsc1x1 hsf hSeq hwr hsc1x0 hcr0x0 hDeq hyy1 noDen hg1c1x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf103 hep0 ha badI hdl hratio hfixed hcf hVeq haz hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq noDen hg1c1x2
            · exact transportLeaf104 hh hres hep0 ha badI hpb1x1 hratio hfixed hcf hVeq haz hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq noDen hg1c1x2
            · exact transportLeaf105 hh hres hep0 ha badI hpb2x1 hratio hfixed hcf hVeq haz hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq noDen hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf106 ho hep0 hm hyd badI hdl hfixed hpeq hg1c1x0 hloss hsc0x1 hsf hcr1x0 hDeq hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf107 hh ho hep0 hyd badI hdl hfixed hff hpe0x1 hpe0x0 hpeq hg1c1x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c1x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf108 hh ho hep0 hyd badI hdl hfixed hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
            · exact transportLeaf109 hh ho hep0 hyd badI hdl hpb1x1 hfixed hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
            · exact transportLeaf110 hh ho hep0 hyd badI hdl hpb2x1 hfixed hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf111 ho hep0 hm hyd badI hdl hfixed hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hsc0x1 hsf hDeq hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf112 hh hep0 ha hyd hzd badI hdl hfixed hff hpe0x0 hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hsc1x1 hsf hwr hDeq hyy1 hg1c1x2
          · exact transportLeaf113 hh hep0 ha hyd hzd badI hdl hfixed hff hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c1x2
  · exact transportLeaf34 hg1c2x0 hfixed noCharge hchgLo

private theorem lossIFixed9R21_zero_int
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
    (hres : -11 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) (rho dn blocks : ℤ) (hfixed : H = 512) (haz : az = 32 * rho) (hden : zd = 512 * dn) (hch : chg = 1024 * blocks) (hpar : g1 = chg ∨ g1 = chg + H) (noDen : zd = 0) (noCharge : chg = 0) :
    48 * (g1 - R) ≤ 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz := by
  by_contra! bad
  have badI : 19 * k + 82 * x + 7 * zz + 0 * chg + (15) * (loss - k) + (26) + 28 * zz + 1 ≤ 48 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hpar with hpar0x0 | hpar1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf90 hep0 hm hzd badI hdl hpeq hloss hsc0x1 hmcap hsf hwr hcr0x0 hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf91 hep0 hzd badI hdl hpe0x0 hpeq hloss hsc1x1 hmcap hsf hwr hcr0x0 hDeq hg1c0x1
          · exact transportLeaf92 hh hep0 hg hzd badI hdl hff hpeq hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf114 hh hep0 hP ha hm badI hdl hcf hff hpeq hloss hsc0x1 hsf hDeq hyy1 hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf115 hh hep0 hP badI hdl hcf hff hpe0x1 hpe0x0 hpeq hg1c0x0 hloss hsc1x1 hsf hsc1x0 hDeq hyy1 hg1c0x1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf116 hep0 ha badI hdl hcf hpeq hmp hg1c0x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hsc1x0 hDeq hg1c0x1
            · exact transportLeaf96 hh hep0 hP hm badI hdl hpb1x1 hcf hff hpeq hmp hg1c0x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
            · exact transportLeaf117 hh hep0 hP hpb2x0 hyd badI hdl hpb2x1 hcf hff hpeq hmp hloss hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf98 hep0 hm hzd badI hdl hpeq hcr2x1 hloss hsc0x1 hmcap hsf hwr hDeq hg1c0x1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf99 hep0 hzd badI hdl hpe0x0 hpeq hcr2x1 hloss hsc1x1 hmcap hsf hwr hDeq hg1c0x1
          · exact transportLeaf100 hh hep0 hg hzd badI hdl hff hpeq hcr2x1 hg1c0x0 hloss hsc1x1 hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c0x1
    · exact transportLeaf9 hchg hfixed hg1c0x0 hpar1x0
  · rcases hpar with hpar0x0 | hpar1x0
    · exact transportLeaf21 hfixed noCharge hg1c1x0 hpar0x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf118 hep0 hm badI hdl hsc0x0 hpeq hloss hsc0x1 hsf hwr hcr0x0 hDeq noDen hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf119 hep0 hzd badI hdl hpe0x0 hpeq hloss hsc1x1 hsf hwr hsc1x0 hcr0x0 hDeq hg1c1x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf103 hep0 ha badI hdl hratio hfixed hcf hVeq haz hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq noDen hg1c1x2
            · exact transportLeaf120 hh hres hep0 ha badI hpb1x1 hratio hfixed hcf hVeq haz hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq noDen hg1c1x2
            · exact transportLeaf121 hh hep0 ha badI hdl hpb2x1 hratio hfixed hcf hVeq haz hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq noDen hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf106 ho hep0 hm hyd badI hdl hfixed hpeq hg1c1x0 hloss hsc0x1 hsf hcr1x0 hDeq hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf107 hh ho hep0 hyd badI hdl hfixed hff hpe0x1 hpe0x0 hpeq hg1c1x0 hloss hsc1x1 hsf hcr1x0 hDeq hyy1 hg1c1x2
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact transportLeaf108 hh ho hep0 hyd badI hdl hfixed hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpb0x1 hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
            · exact transportLeaf109 hh ho hep0 hyd badI hdl hpb1x1 hfixed hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
            · exact transportLeaf110 hh ho hep0 hyd badI hdl hpb2x1 hfixed hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf111 ho hep0 hm hyd badI hdl hfixed hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hsc0x1 hsf hDeq hg1c1x2
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact transportLeaf112 hh hep0 ha hyd hzd badI hdl hfixed hff hpe0x0 hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hsc1x1 hsf hwr hDeq hyy1 hg1c1x2
          · exact transportLeaf122 hh ho hep0 hyd hzd badI hdl hfixed hff hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hmcap hsf hpe1x0 hwr hDeq hyy1 hg1c1x2
  · exact transportLeaf34 hg1c2x0 hfixed noCharge hchgLo

theorem TerminalPointRows.loss_I_Fixed9R21 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (az orderH charge : ℤ) (hH : 16 ≤ orderH)
    (ratioOrder : 4 * az = n.secondDenominator + 4 * n.terminalDenominator +
      3 * n.terminalVOrder - n.resultantDirection - n.finalSource)
    (chargeNonnegative : 0 ≤ charge) (chargeLower : n.secondNumerator - orderH ≤ charge)
    (g1ZeroOrH : n.secondNumerator ≤ 0 ∨ orderH ≤ n.secondNumerator)
    (g1HOr2H : n.secondNumerator ≤ orderH ∨ 2 * orderH ≤ n.secondNumerator)
    (ratioGap : 16 * az ≤ 5 * orderH ∨ 6 * orderH ≤ 16 * az)
    (rho dn blocks : ℤ) (hfix : orderH=512) (azFix : az=32*rho) (dFix : n.secondDenominator=512*dn) (cFix : charge=1024*blocks) (par : n.secondNumerator=charge ∨ n.secondNumerator=charge+orderH) (noDen : n.secondDenominator=0) (noCharge : charge=0) :
    48 * (n.secondNumerator - n.firstDirection) ≤ 19 * n.determinant + 82 * n.terminalDenominator + 7 * n.finalSource + 0 * charge + (15) * n.signedCost + 28 * k.isNode * n.finalSource + k.lossIBonusFixed9R21 := by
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
    simp only [TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusFixed9R21, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossIFixed9R21_exterior_int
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
       charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_ext rfl) ratioGap rho dn blocks hfix azFix dFix cFix par noDen noCharge
    unfold TerminalPointNumbers.signedCost
    linarith only [hgoal]
  | high =>
    simp only [TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusFixed9R21, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossIFixed9R21_high_int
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
      (by have := data.high_resultant rfl (Or.inl rfl); omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap rho dn blocks hfix azFix dFix cFix par noDen noCharge
    unfold TerminalPointNumbers.signedCost
    linarith only [hgoal]
  | exception =>
    simp only [TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusFixed9R21, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossIFixed9R21_exception_int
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
      (by have := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap rho dn blocks hfix azFix dFix cFix par noDen noCharge
    unfold TerminalPointNumbers.signedCost
    linarith only [hgoal]
  | three =>
    simp only [TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusFixed9R21, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossIFixed9R21_three_int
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
      (by have := data.three_resultant rfl; omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap rho dn blocks hfix azFix dFix cFix par noDen noCharge
    unfold TerminalPointNumbers.signedCost
    linarith only [hgoal]
  | one =>
    simp only [TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusFixed9R21, mul_one] at hsc hpe hpb ⊢
    have hgoal := lossIFixed9R21_one_int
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
      (by have := data.one_resultant rfl; omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap rho dn blocks hfix azFix dFix cFix par noDen noCharge
    unfold TerminalPointNumbers.signedCost
    linarith only [hgoal]
  | zero =>
    simp only [TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonusFixed9R21, mul_one] at hsc hpe hpb ⊢
    have hgoal := lossIFixed9R21_zero_int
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
      (by have := data.zero_resultant rfl; omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap rho dn blocks hfix azFix dFix cFix par noDen noCharge
    unfold TerminalPointNumbers.signedCost
    linarith only [hgoal]

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
