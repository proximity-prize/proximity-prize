import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalTransportBonuses6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false

def TerminalSiteKind.lossPowerBonus6416_1 : TerminalSiteKind → ℤ
  | .three => -18313
  | .one => 16269
  | .zero => 16269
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

private theorem step1exterior0 {o g1 P wp m zz e2 k loss R fw x ep chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, hcf, hchg, hdl, hep0, hg1c0x1, hloss, hm, ho, hpeq, hsc0x1, hsf]

private theorem step1exterior1 {o g1 P wp m zz e2 k loss R fw x ep chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x1 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  omega

private theorem step1exterior2 {o g1 P wp m zz e2 k loss R fw x ep chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, hcf, hchg, hdl, hep0, hg1c2x2, hloss, hm, ho, hpeq, hsc0x1, hsf]

private theorem step1exterior3 {o g1 P wp m zz e2 k loss R fw x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hH, hP, hcf, hchgLo, hdl, hep0, hg1c3x0, hg1c3x2, hloss, hm, ho, hpeq, hsc0x1, hsf]

private theorem step1exterior4 {o g1 P wp m zz e2 th k loss R fw x ep chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, hcf, hchg, hdl, hep0, hg1c0x1, hloss, hmcap, ho, hpe0x0, hpeq, hsc1x1, hsf]

private theorem step1exterior5 {a h o g g1 wp m yy zz e2 th k R x ep chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step1exterior6 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x1 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x0 : th ≤ 2 * m) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1exterior7 {a h o g g1 zd wp m yy zz e2 th k kr R x Vv sc ep chg az : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hh : 0 ≤ h) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  rcases (show az ≤ (0) ∨ (1) ≤ az by omega) with split2|split2
  · rcases (show e2 ≤ (-1) ∨ (0) ≤ e2 by omega) with split1|split1
    · linarith only [badI, hDeq, hSeq, hVeq, hchg, hcr0x0, hdeq, hdl, hep0, hff, hg, hg1c1x0, hg1c1x1, hh, hmcap, hpe1x0, hratio, hsc1x0, hsf, hwr, hyy1, hzd, split2, split1]
    · linarith only [badI, hDeq, hSeq, hVeq, hchg, hcr0x0, hdeq, hdl, hep0, hff, hg, hg1c1x0, hg1c1x1, hh, hmcap, hpe1x0, hratio, hsc1x0, hsf, hwr, hyy1, hzd, split2, split1]
  · rcases (show o ≤ (2) ∨ (3) ≤ o by omega) with split1|split1
    · linarith only [badI, hDeq, hSeq, hVeq, hchg, hcr0x0, hdeq, hdl, hep0, hff, hg, hg1c1x0, hg1c1x1, hh, hmcap, hpe1x0, hratio, hsc1x0, hsf, hwr, hyy1, hzd, split2, split1]
    · linarith only [badI, hDeq, hSeq, hVeq, hchg, hcr0x0, hdeq, hdl, hep0, hff, hg, hg1c1x0, hg1c1x1, hh, hmcap, hpe1x0, hratio, hsc1x0, hsf, hwr, hyy1, hzd, split2, split1]

private theorem step1exterior8 {o g1 P wp m zz e2 th k loss R fw x ep chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x1 : zz = 1) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x0 : th ≤ 2 * m) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) : False := by
  omega

private theorem step1exterior9 {o g g1 P wp m zz e2 k R x ep pb chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg : 0 ≤ g) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hm : 0 ≤ m) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb0x1 : pb = 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, hcf, hchg, hdl, hep0, hg, hg1c1x0, hg1c1x1, hm, hmp, ho, hpb0x1, hsf]

private theorem step1exterior10 {h o g g1 P wp m zz e2 th k R x ep pb chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hh : 0 ≤ h) (hm : 0 ≤ m) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hP, hcf, hchg, hdl, hep0, hg1c1x0, hg1c1x1, hh, hm, hmp, ho, hpb1x1, hsf, hwr]

private theorem step1exterior11 {h o g g1 P wp m zz e2 th k R x ep pb chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hh : 0 ≤ h) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  omega

private theorem step1exterior12 {a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c1x1 : zz = 1) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) (ha : 0 ≤ a) (ho : 0 ≤ o) (hg1_0 : 0 ≤ g1) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmp : g - R - pb ≤ P) (hcf : P = e2 + 2 * wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hyy0 : 0 ≤ yy) (hep1 : 2 * ep - m ≤ 1) (hsc1x0 : th ≤ 2 * m) (hg1c1x0 : g1 = 0) : False := by
  rcases (show az - x ≤ (0) ∨ (1) ≤ az - x by omega) with split1|split1
  · linarith only [badI, hDeq, hSeq, hVeq, hchg, hcr2x0, hcr2x1, hdeq, hdl, hep0, hff, hg, hg1c1x1, hh, hloss, hmcap, hpe1x0, hpeq, hratio, hsc1x1, hsf, hwr, hyd, hyy1, hzd, ha, ho, hg1_0, hP, hwp, hm, hmp, hcf, hH, hchgLo, hyy0, hep1, hsc1x0, hg1c1x0, split1]
  · linarith only [badI, hDeq, hSeq, hVeq, hchg, hcr2x0, hcr2x1, hdeq, hdl, hep0, hff, hg, hg1c1x1, hh, hloss, hmcap, hpe1x0, hpeq, hratio, hsc1x1, hsf, hwr, hyd, hyy1, hzd, ha, ho, hg1_0, hP, hwp, hm, hmp, hcf, hH, hchgLo, hyy0, hep1, hsc1x0, hg1c1x0, split1]

private theorem step1exterior13 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hchg, hcr0x0, hdl, hep0, hg1c2x2, hloss, hmcap, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1exterior14 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg0x0 : 16 * az ≤ 4 * H) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hchg, hcr0x0, hdeq, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hpe1x0, hpeq, hratio, hrg0x0, hsc1x1, hsf, hwr, hzd]

private theorem step1exterior15 {o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc pb chg H az : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb0x1 : pb = 0) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, hcf, hchg, hcr0x0, hdeq, hg1c2x0, hg1c2x2, hloss, hmcap, hmp, hpb0x1, hpeq, hratio, hrg1x0, hsc1x1, hsf, hwr, hzd]

private theorem step1exterior16 {h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb1x0 : 0 ≤ th - ep - h) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, hcf, hchg, hcr0x0, hdeq, hep0, hg1c2x0, hg1c2x2, hh, hloss, hmp, hpb1x0, hpb1x1, hpeq, hratio, hrg1x0, hsc1x1, hsf, hwr, hzd]

private theorem step1exterior17 {h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1exterior18 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : g1 = H) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1exterior19 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : g1 = H) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1exterior20 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : g1 = H) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1exterior21 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : g1 = H) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1exterior22 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr0x0, hdl, hep0, hg1c3x0, hg1c3x2, hloss, hmcap, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1exterior23 {a o g g1 P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hH, ha, hcf, hchgLo, hdl, hep0, hg1c3x0, hg1c3x2, hloss, hmcap, hmp, hpb0x1, hpe1x0, hpeq, hsc1x1, hsf, hwr]

private theorem step1exterior24 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hcf, hchgLo, hcr0x0, hdl, hep0, hg1c3x0, hg1c3x2, hh, hloss, hmcap, hmp, hpb1x1, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1exterior25 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1exterior26 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x1 : zd = 0) (hg1c3x2 : zz = 0) (hh : 0 ≤ h) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c3x0, hg1c3x1, hg1c3x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1exterior27 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x1 : zd = 0) (hg1c3x2 : zz = 0) (hh : 0 ≤ h) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c3x0, hg1c3x1, hg1c3x2, hh, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1exterior28 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x1 : zd = 0) (hg1c3x2 : zz = 0) (hh : 0 ≤ h) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c3x0, hg1c3x1, hg1c3x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1exterior29 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x1 : zd = 0) (hg1c3x2 : zz = 0) (hh : 0 ≤ h) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c3x0, hg1c3x1, hg1c3x2, hh, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem leaf1_exterior_int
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
    (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 0 ∧ zz = 1) ∨ (g1 = H ∧ zd = 0 ∧ zz = 0) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 0)) (hrg : 16 * az ≤ 4 * H ∨ 6 * H ≤ 16 * az) :
    10000 * (g1 - R) ≤ 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) := by
  by_contra! bad
  have badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; omega
  rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩ | ⟨hg1c3x0,hg1c3x1,hg1c3x2⟩
    · exact step1exterior0 badI hDeq hP hcf hchg hdl hep0 hg1c0x1 hloss hm ho hpeq hsc0x1 hsf
    · exact step1exterior1 badI hDeq hP hcf hchg hdl hep0 hg1c1x1 hloss hm ho hpeq hsc0x1 hsf
    · exact step1exterior2 badI hDeq hP hcf hchg hdl hep0 hg1c2x2 hloss hm ho hpeq hsc0x1 hsf
    · exact step1exterior3 badI hDeq hH hP hcf hchgLo hdl hep0 hg1c3x0 hg1c3x2 hloss hm ho hpeq hsc0x1 hsf
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩ | ⟨hg1c3x0,hg1c3x1,hg1c3x2⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact step1exterior4 badI hDeq hP hcf hchg hdl hep0 hg1c0x1 hloss hmcap ho hpe0x0 hpeq hsc1x1 hsf
      · exact step1exterior5 badI hDeq hchg hdl hep0 hff hg hg1c0x0 hg1c0x1 hh hmcap ho hpe1x0 hsf hwp hwr hyy1
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1exterior6 badI hDeq hchg hcr0x0 hdl hep0 hg1c1x1 hloss hpe0x0 hpeq hsc1x0 hsc1x1 hsf hwr hzd
        · exact step1exterior7 badI hDeq hSeq hVeq hchg hcr0x0 hdeq hdl hep0 hff hg hg1c1x0 hg1c1x1 hh hmcap hpe1x0 hratio hsc1x0 hsf hwr hyy1 hzd
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1exterior8 badI hDeq hP hcf hchg hdl hep0 hg1c1x1 hloss ho hpe0x0 hpeq hsc1x0 hsc1x1 hsf
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step1exterior9 badI hDeq hP hcf hchg hdl hep0 hg hg1c1x0 hg1c1x1 hm hmp ho hpb0x1 hsf
          · exact step1exterior10 badI hDeq hP hcf hchg hdl hep0 hg1c1x0 hg1c1x1 hh hm hmp ho hpb1x1 hsf hwr
          · exact step1exterior11 badI hDeq hP hcf hchg hdl hep0 hg1c1x0 hg1c1x1 hh hmcap hmp ho hpb2x1 hsc1x0 hsf hwr
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1exterior8 badI hDeq hP hcf hchg hdl hep0 hg1c1x1 hloss ho hpe0x0 hpeq hsc1x0 hsc1x1 hsf
        · exact step1exterior12 badI hDeq hSeq hVeq hchg hcr2x0 hcr2x1 hdeq hdl hep0 hff hg hg1c1x1 hh hloss hmcap hpe1x0 hpeq hratio hsc1x1 hsf hwr hyd hyy1 hzd ha ho hg1_0 hP hwp hm hmp hcf hH hchgLo hyy0 hep1 hsc1x0 hg1c1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1exterior13 badI hDeq hchg hcr0x0 hdl hep0 hg1c2x2 hloss hmcap hpe0x0 hpeq hsc1x1 hsf hwr hzd
        · rcases hrg with hrg0x0 | hrg1x0
          · exact step1exterior14 badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq hdl hep0 hg1c2x0 hg1c2x2 hloss hpe1x0 hpeq hratio hrg0x0 hsc1x1 hsf hwr hzd
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step1exterior15 badI hDeq hSeq hVeq hcf hchg hcr0x0 hdeq hg1c2x0 hg1c2x2 hloss hmcap hmp hpb0x1 hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
            · exact step1exterior16 badI hDeq hSeq hVeq hcf hchg hcr0x0 hdeq hep0 hg1c2x0 hg1c2x2 hh hloss hmp hpb1x0 hpb1x1 hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
            · exact step1exterior17 badI hDeq hSeq hVeq hcf hchg hcr0x0 hdeq hep0 hg1c2x0 hg1c2x2 hh hloss hmp hpb2x0 hpb2x1 hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1exterior18 badI hDeq hH hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
        · exact step1exterior19 badI hDeq hH hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1exterior20 badI hDeq hH hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
        · exact step1exterior21 badI hDeq hH hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1exterior22 badI hDeq hH hchgLo hcr0x0 hdl hep0 hg1c3x0 hg1c3x2 hloss hmcap hpe0x0 hpeq hsc1x1 hsf hwr hzd
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step1exterior23 badI hDeq hH ha hcf hchgLo hdl hep0 hg1c3x0 hg1c3x2 hloss hmcap hmp hpb0x1 hpe1x0 hpeq hsc1x1 hsf hwr
          · exact step1exterior24 badI hDeq hH hcf hchgLo hcr0x0 hdl hep0 hg1c3x0 hg1c3x2 hh hloss hmcap hmp hpb1x1 hpeq hsc1x1 hsf hwr hzd
          · exact step1exterior25 badI hDeq hH hcf hchgLo hcr0x0 hdl hep0 hg1c3x0 hg1c3x2 hh hloss hmcap hmp hpb2x1 hpeq hsc1x1 hsf hwr hzd
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1exterior26 badI hDeq hH hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c3x0 hg1c3x1 hg1c3x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
        · exact step1exterior27 badI hDeq hH hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c3x0 hg1c3x1 hg1c3x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1exterior28 badI hDeq hH hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c3x0 hg1c3x1 hg1c3x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
        · exact step1exterior29 badI hDeq hH hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c3x0 hg1c3x1 hg1c3x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1


private theorem step1high0 {o g1 P wp m zz e2 k loss R fw x ep chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, hcf, hchg, hdl, hep0, hg1c0x1, hloss, hm, ho, hpeq, hsc0x1, hsf]

private theorem step1high1 {a o g1 wp m zz e2 k R x ep chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (ha : a = 0) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, ha, hchg, hdl, hep0, hg1c0x0, hg1c0x1, hm, ho, hpe0x1, hsf, hwp]

private theorem step1high2 {a o g1 wp m zz e2 th k R x ep chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (ha : a = 0) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, ha, hchg, hdl, hep0, hg1c0x0, hg1c0x1, hm, hmcap, ho, hpe1x0, hsf, hwp]

private theorem step1high3 {o g1 P wp m zz e2 k loss R fw x ep chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  omega

private theorem step1high4 {a o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 0) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hres : 0 ≤ a + zz + 4 * sc) (hsc1x0 : th ≤ 2 * m) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1high5 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg0x0 : 16 * az ≤ 4 * H) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hchg, hcr0x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hpe1x0, hpeq, hratio, hrg0x0, hsc1x1, hsf, hwr, hzd]

private theorem step1high6 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H az : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1high7 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1high8 {a o g g1 yd zd wp m zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 0) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, ha, hchg, hcr1x0, hcr1x1, hdl, hep0, hg1c1x0, hg1c1x1, hg1c1x2, hmcap, ho, hpe1x0, hsf, hwr, hyd]

private theorem step1high9 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1high10 {a o g g1 yd zd wp m zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 0) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, ha, hchg, hcr2x0, hcr2x1, hdl, hep0, hg1c1x0, hg1c1x1, hg1c1x2, hmcap, ho, hpe1x0, hsf, hwr, hyd]

private theorem step1high11 {o g1 P wp m zz e2 k loss R fw x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hH, hP, hcf, hchgLo, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hm, ho, hpeq, hsc0x1, hsf]

private theorem step1high12 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1high13 {a o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 0) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1high14 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1high15 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1high16 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1high17 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem leaf1_high_int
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
    (hres : 0 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 4 * H ∨ 6 * H ≤ 16 * az) :
    10000 * (g1 - R) ≤ 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) := by
  by_contra! bad
  have badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact step1high0 badI hDeq hP hcf hchg hdl hep0 hg1c0x1 hloss hm ho hpeq hsc0x1 hsf
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact step1high1 badI hDeq ha hchg hdl hep0 hg1c0x0 hg1c0x1 hm ho hpe0x1 hsf hwp
      · exact step1high2 badI hDeq ha hchg hdl hep0 hg1c0x0 hg1c0x1 hm hmcap ho hpe1x0 hsf hwp
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact step1high3 badI hDeq hP hcf hchg hdl hep0 hg1c1x2 hloss hm ho hpeq hsc0x1 hsf
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1high4 badI hDeq hSeq ha hchg hcr0x0 hep0 hg1c1x2 hloss hpe0x0 hpeq hres hsc1x0 hsc1x1 hsf hwr hzd
        · rcases hrg with hrg0x0 | hrg1x0
          · exact step1high5 badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hloss hpe1x0 hpeq hratio hrg0x0 hsc1x1 hsf hwr hzd
          · exact step1high6 badI hDeq hSeq hVeq ha hchg hcr0x0 hdeq hg1c1x0 hg1c1x2 hloss hmcap hpe1x0 hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1high7 badI hDeq hH hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
        · exact step1high8 badI hDeq hH ha hchg hcr1x0 hcr1x1 hdl hep0 hg1c1x0 hg1c1x1 hg1c1x2 hmcap ho hpe1x0 hsf hwr hyd
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1high9 badI hDeq hH hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
        · exact step1high10 badI hDeq hH ha hchg hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x1 hg1c1x2 hmcap ho hpe1x0 hsf hwr hyd
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact step1high11 badI hDeq hH hP hcf hchgLo hdl hep0 hg1c2x0 hg1c2x2 hloss hm ho hpeq hsc0x1 hsf
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1high12 badI hDeq hH hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hpe0x0 hpeq hsc1x1 hsf hwr hzd
        · exact step1high13 badI hDeq hH ha hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hpe1x0 hpeq hsc1x1 hsf hwr hzd
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1high14 badI hDeq hH hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
        · exact step1high15 badI hDeq hH hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1high16 badI hDeq hH hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
        · exact step1high17 badI hDeq hH hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1


private theorem step1exception0 {o g1 P wp m zz e2 k loss R fw x ep chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, hcf, hchg, hdl, hep0, hg1c0x1, hloss, hm, ho, hpeq, hsc0x1, hsf]

private theorem step1exception1 {a h o g1 P wp m yy zz e2 k loss R fw x ep chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (ha : 1 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step1exception2 {o g1 P wp m zz e2 k loss R fw x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hH, hP, hcf, hchgLo, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hm, ho, hpeq, hsc0x1, hsf]

private theorem step1exception3 {o g1 wp m zz e2 th k loss R fw x ep chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hchg, hdl, hep0, hg1c0x1, hloss, hmcap, ho, hpe0x0, hpeq, hsc1x1, hsf, hwp]

private theorem step1exception4 {o g1 P wp m zz e2 th k loss R fw x ep chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x0 : th ≤ 2 * m) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) : False := by
  omega

private theorem step1exception5 {o g1 P wp m zz e2 th k loss R fw x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hH, hP, hcf, hchgLo, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, ho, hpe0x0, hpeq, hsc1x1, hsf]

private theorem step1exception6 {a h o g g1 wp m yy zz e2 th k R x ep chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (ha : 1 ≤ a) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step1exception7 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg0x0 : 16 * az ≤ 4 * H) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hchg, hcr0x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hpe1x0, hpeq, hratio, hrg0x0, hsc1x1, hsf, hwr, hzd]

private theorem step1exception8 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc pb chg H az : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, ha, hcf, hchg, hcr0x0, hdeq, hg1c1x0, hg1c1x1, hg1c1x2, hloss, hmp, hpb0x1, hpe1x0, hpeq, hratio, hrg1x0, hsc1x1, hsf, hwr]

private theorem step1exception9 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, ha, hcf, hchg, hcr0x0, hdeq, hep0, hg1c1x0, hg1c1x1, hg1c1x2, hh, hloss, hmp, hpb1x1, hpe1x0, hpeq, hratio, hrg1x0, hsc1x1, hsf, hwr]

private theorem step1exception10 {h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1exception11 {a h o g1 yd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hm, hmcap, ho, hpe1x0, hsf, hyd, hyy1]

private theorem step1exception12 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1exception13 {a o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 1 ≤ a) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hH, ha, hcf, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x1, hg1c2x2, hloss, hmp, hpb0x1, hpe1x0, hpeq, hsc1x1, hsf, hwr]

private theorem step1exception14 {a h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 1 ≤ a) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hH, ha, hcf, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x1, hg1c2x2, hh, hloss, hmp, hpb1x1, hpe1x0, hpeq, hsc1x1, hsf, hwr]

private theorem step1exception15 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1exception16 {a h o g1 yd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hm, hmcap, ho, hpe1x0, hsf, hyd, hyy1]

private theorem step1exception17 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem leaf1_exception_int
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
    (hres : 0 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 4 * H ∨ 6 * H ≤ 16 * az) :
    10000 * (g1 - R) ≤ 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) := by
  by_contra! bad
  have badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (0) + 1 ≤ 10000 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; omega
  rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · exact step1exception0 badI hDeq hP hcf hchg hdl hep0 hg1c0x1 hloss hm ho hpeq hsc0x1 hsf
    · exact step1exception1 badI hDeq hP ha hcf hchg hdl hep0 hff hg1c1x2 hh hloss hm hpeq hsc0x1 hsf hyy1
    · exact step1exception2 badI hDeq hH hP hcf hchgLo hdl hep0 hg1c2x0 hg1c2x2 hloss hm ho hpeq hsc0x1 hsf
  · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
    · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
      · exact step1exception3 badI hDeq hchg hdl hep0 hg1c0x1 hloss hmcap ho hpe0x0 hpeq hsc1x1 hsf hwp
      · exact step1exception4 badI hDeq hP hcf hchg hdl hep0 hg1c1x2 hloss ho hpe0x0 hpeq hsc1x0 hsc1x1 hsf
      · exact step1exception5 badI hDeq hH hP hcf hchgLo hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap ho hpe0x0 hpeq hsc1x1 hsf
    · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
      · exact step1exception6 badI hDeq ha hchg hdl hep0 hff hg hg1c0x0 hg1c0x1 hh hmcap hpe1x0 hsf hwp hwr hyy1
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · rcases hrg with hrg0x0 | hrg1x0
            · exact step1exception7 badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hloss hpe1x0 hpeq hratio hrg0x0 hsc1x1 hsf hwr hzd
            · exact step1exception8 badI hDeq hSeq hVeq ha hcf hchg hcr0x0 hdeq hg1c1x0 hg1c1x1 hg1c1x2 hloss hmp hpb0x1 hpe1x0 hpeq hratio hrg1x0 hsc1x1 hsf hwr
          · rcases hrg with hrg0x0 | hrg1x0
            · exact step1exception7 badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hloss hpe1x0 hpeq hratio hrg0x0 hsc1x1 hsf hwr hzd
            · exact step1exception9 badI hDeq hSeq hVeq ha hcf hchg hcr0x0 hdeq hep0 hg1c1x0 hg1c1x1 hg1c1x2 hh hloss hmp hpb1x1 hpe1x0 hpeq hratio hrg1x0 hsc1x1 hsf hwr
          · rcases hrg with hrg0x0 | hrg1x0
            · exact step1exception7 badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hloss hpe1x0 hpeq hratio hrg0x0 hsc1x1 hsf hwr hzd
            · exact step1exception10 badI hDeq hSeq hVeq hcf hchg hcr0x0 hdeq hep0 hg1c1x0 hg1c1x2 hh hloss hmp hpb2x0 hpb2x1 hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
        · exact step1exception11 badI hDeq hH hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hm hmcap ho hpe1x0 hsf hyd hyy1
        · exact step1exception12 badI hDeq hH hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step1exception13 badI hDeq hH ha hcf hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x1 hg1c2x2 hloss hmp hpb0x1 hpe1x0 hpeq hsc1x1 hsf hwr
          · exact step1exception14 badI hDeq hH ha hcf hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x1 hg1c2x2 hh hloss hmp hpb1x1 hpe1x0 hpeq hsc1x1 hsf hwr
          · exact step1exception15 badI hDeq hH hcf hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hh hloss hmp hpb2x0 hpb2x1 hpeq hsc1x1 hsf hwr hzd
        · exact step1exception16 badI hDeq hH hchgLo hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hm hmcap ho hpe1x0 hsf hyd hyy1
        · exact step1exception17 badI hDeq hH hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1


private theorem step1three0 {a h o g1 wp yy zz e2 k loss R fw x sc chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (-18313) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchg : 0 ≤ chg) (hff : a + h = 2 * o + yy) (hg1c0x1 : zz = 0) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hpeq : fw = wp + (R - g1)) (hres : 18 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchg, hff, hg1c0x1, hh, hloss, hpeq, hres, hsc0x1, hsf, hwp, hyy1]

private theorem step1three1 {a h o g1 wp m yy zz e2 th k R x sc ep chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (-18313) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchg : 0 ≤ chg) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 2 ≤ h) (hmcap : m + 4 ≤ 2 * th) (hpe0x1 : ep ≤ a + 2 * R) (hres : 18 ≤ a + zz + 4 * sc) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchg, hep0, hff, hg1c0x0, hg1c0x1, hh, hmcap, hpe0x1, hres, hsc1x0, hsf, hwp, hyy1]

private theorem step1three2 {a h o g1 wp m yy zz e2 th k R x sc ep chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (-18313) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 2 ≤ h) (hmcap : m + 4 ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hres : 18 ≤ a + zz + 4 * sc) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchg, hdl, hep0, hff, hg1c0x0, hg1c0x1, hh, hmcap, hpe1x0, hres, hsf, hwp, hyy1]

private theorem step1three3 {a h o g1 P wp yy zz e2 k loss R fw x sc chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (-18313) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (ha : a = 1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hff : a + h = 2 * o + yy) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hpeq : fw = wp + (R - g1)) (hres : 18 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step1three4 {a o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (-18313) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hres : 18 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchg, hcr0x0, hep0, hg1c1x2, hloss, hmcap, hpe0x0, hpeq, hres, hsc1x1, hsf, hwr, hzd]

private theorem step1three5 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H az : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (-18313) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 18 ≤ a + zz + 4 * sc) (hrg0x0 : 16 * az ≤ 4 * H) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hchg, hcr0x0, hdeq, hg1c1x0, hg1c1x2, hloss, hpe1x0, hpeq, hratio, hres, hrg0x0, hsc1x1, hsf, hwr, hzd]

private theorem step1three6 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H az : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (-18313) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, ha, hchg, hcr0x0, hdeq, hg1c1x0, hg1c1x2, hloss, hmcap, hpe1x0, hpeq, hratio, hrg1x0, hsc1x1, hsf, hwr, hzd]

private theorem step1three7 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (-18313) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1three8 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (-18313) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hmcap : m + 4 ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1three9 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (-18313) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1three10 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (-18313) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 1) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hmcap : m + 4 ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hmcap, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1three11 {a h o g1 P wp m yy zz e2 k loss R fw x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (-18313) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (ha : a = 1) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hP, ha, hcf, hchgLo, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hloss, hm, hpeq, hsc0x1, hsf, hyy1]

private theorem step1three12 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (-18313) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1three13 {a o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (-18313) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 1) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hpe1x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1three14 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (-18313) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1three15 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (-18313) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hmcap : m + 4 ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1three16 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (-18313) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1three17 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (-18313) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 1) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hmcap : m + 4 ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hmcap, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem leaf1_three_int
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
    (hres : 18 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 4 * H ∨ 6 * H ≤ 16 * az) :
    10000 * (g1 - R) ≤ 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (-18313) := by
  by_contra! bad
  have badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (-18313) + 1 ≤ 10000 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact step1three0 badI hDeq hSeq ha hchg hff hg1c0x1 hh hloss hpeq hres hsc0x1 hsf hwp hyy1
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact step1three1 badI hDeq hSeq ha hchg hep0 hff hg1c0x0 hg1c0x1 hh hmcap hpe0x1 hres hsc1x0 hsf hwp hyy1
      · exact step1three2 badI hDeq hSeq ha hchg hdl hep0 hff hg1c0x0 hg1c0x1 hh hmcap hpe1x0 hres hsf hwp hyy1
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact step1three3 badI hDeq hP hSeq ha hcf hchg hff hg1c1x2 hh hloss hpeq hres hsc0x1 hsf hyy1
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1three4 badI hDeq hSeq ha hchg hcr0x0 hep0 hg1c1x2 hloss hmcap hpe0x0 hpeq hres hsc1x1 hsf hwr hzd
        · rcases hrg with hrg0x0 | hrg1x0
          · exact step1three5 badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq hg1c1x0 hg1c1x2 hloss hpe1x0 hpeq hratio hres hrg0x0 hsc1x1 hsf hwr hzd
          · exact step1three6 badI hDeq hSeq hVeq ha hchg hcr0x0 hdeq hg1c1x0 hg1c1x2 hloss hmcap hpe1x0 hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1three7 badI hDeq hH hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
        · exact step1three8 badI hDeq hH hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1three9 badI hDeq hH hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
        · exact step1three10 badI hDeq hH ha hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hmcap hpe1x0 hsf hwr hyd hyy1
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact step1three11 badI hDeq hH hP ha hcf hchgLo hdl hep0 hff hg1c2x0 hg1c2x2 hh hloss hm hpeq hsc0x1 hsf hyy1
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1three12 badI hDeq hH hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hpe0x0 hpeq hsc1x1 hsf hwr hzd
        · exact step1three13 badI hDeq hH ha hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hpe1x0 hpeq hsc1x1 hsf hwr hzd
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1three14 badI hDeq hH hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
        · exact step1three15 badI hDeq hH hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1three16 badI hDeq hH hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
        · exact step1three17 badI hDeq hH ha hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hmcap hpe1x0 hsf hwr hyd hyy1


private theorem step1one0 {a h o g1 P wp yy zz e2 k loss R fw x sc chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hff : a + h = 2 * o + yy) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hres : -10 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step1one1 {a h o g1 P wp yy zz e2 k loss R fw x sc chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hff : a + h = 2 * o + yy) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hpeq : fw = wp + (R - g1)) (hres : -10 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step1one2 {o g1 P wp m zz e2 k loss R fw x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hH, hP, hcf, hchgLo, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hm, ho, hpeq, hsc0x1, hsf]

private theorem step1one3 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hchg, hcr0x0, hdl, hep0, hg1c0x1, hloss, hmcap, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1one4 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hres : -10 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1one5 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x0 : th ≤ 2 * m) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1one6 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg0x0 : 16 * az ≤ 4 * H) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hchg, hcr0x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hpe1x0, hpeq, hratio, hrg0x0, hsc1x1, hsf, hwr, hzd]

private theorem step1one7 {o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc pb chg H az : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb0x1 : pb = 0) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, hcf, hchg, hcr0x0, hdeq, hg1c1x0, hg1c1x2, hloss, hmcap, hmp, hpb0x1, hpeq, hratio, hrg1x0, hsc1x1, hsf, hwr, hzd]

private theorem step1one8 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - 1 - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, ha, hcf, hchg, hcr0x0, hdeq, hep0, hg1c1x0, hg1c1x1, hg1c1x2, hh, hloss, hmp, hpb1x1, hpe1x0, hpeq, hratio, hrg1x0, hsc1x1, hsf, hwr]

private theorem step1one9 {h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - 1 - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h - 1) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1one10 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1one11 {a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmp : g - 1 - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hres : -10 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hh : -1 ≤ h) (ho : -1 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th) (hff : a + h = 2 * o + yy) (hdl : 2 * ep - 2 ≤ k) (hVeq : Vv = kr - 2 * x) (hH : 16 ≤ H) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hyy0 : 0 ≤ yy) (hyy1 : yy ≤ 1) (hep0 : 0 ≤ 2 * ep - m) (hep1 : 2 * ep - m ≤ 1) (hsc1x0 : th ≤ 2 * m) (hpb0x0 : th - ep - h - 1 ≤ 0) (hcr0x1 : g + zd ≤ g1 + yd) : False := by
  rcases (show az - x ≤ (0) ∨ (1) ≤ az - x by omega) with split1|split1
  · linarith only [badI, hDeq, hSeq, ha, hcf, hchg, hchgLo, hcr0x0, hdeq, hg1c2x0, hg1c2x1, hg1c2x2, hloss, hmp, hpb0x1, hpe1x0, hpeq, hres, hsc1x1, hsf, hwr, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hff, hdl, hVeq, hH, hratio, hyy0, hyy1, hep0, hep1, hsc1x0, hpb0x0, hcr0x1, split1]
  · linarith only [badI, hDeq, hSeq, ha, hcf, hchg, hchgLo, hcr0x0, hdeq, hg1c2x0, hg1c2x1, hg1c2x2, hloss, hmp, hpb0x1, hpe1x0, hpeq, hres, hsc1x1, hsf, hwr, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hff, hdl, hVeq, hH, hratio, hyy0, hyy1, hep0, hep1, hsc1x0, hpb0x0, hcr0x1, split1]

private theorem step1one12 {a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - 1 - R - pb ≤ P) (hpb1x0 : 0 ≤ th - ep - h - 1) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hres : -10 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (ha : 0 ≤ a) (ho : -1 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th) (hff : a + h = 2 * o + yy) (hdl : 2 * ep - 2 ≤ k) (hVeq : Vv = kr - 2 * x) (hchg : 0 ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hyy0 : 0 ≤ yy) (hyy1 : yy ≤ 1) (hep1 : 2 * ep - m ≤ 1) (hsc1x0 : th ≤ 2 * m) (hcr0x1 : g + zd ≤ g1 + yd) : False := by
  rcases (show az - x ≤ (0) ∨ (1) ≤ az - x by omega) with split1|split1
  · linarith only [badI, hDeq, hH, hSeq, hcf, hchgLo, hcr0x0, hdeq, hep0, hg1c2x0, hg1c2x1, hg1c2x2, hh, hloss, hmp, hpb1x0, hpb1x1, hpe1x0, hpeq, hres, hsc1x1, hsf, hwr, ha, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hff, hdl, hVeq, hchg, hratio, hyy0, hyy1, hep1, hsc1x0, hcr0x1, split1]
  · linarith only [badI, hDeq, hH, hSeq, hcf, hchgLo, hcr0x0, hdeq, hep0, hg1c2x0, hg1c2x1, hg1c2x2, hh, hloss, hmp, hpb1x0, hpb1x1, hpe1x0, hpeq, hres, hsc1x1, hsf, hwr, ha, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hff, hdl, hVeq, hchg, hratio, hyy0, hyy1, hep1, hsc1x0, hcr0x1, split1]

private theorem step1one13 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - 1 - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h - 1) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1one14 {a h o g1 yd P wp m yy zz e2 th k loss R fw x ep chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x0 : th ≤ 2 * m) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  rcases (show ep ≤ (0) ∨ (1) ≤ ep by omega) with split2|split2
  · rcases (show wp ≤ (0) ∨ (1) ≤ wp by omega) with split1|split1
    · linarith only [badI, hDeq, hP, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1c0x1, hh, hloss, hmcap, hpe0x1, hpeq, hsc1x0, hsc1x1, hsf, hyd, hyy1, split2, split1]
    · linarith only [badI, hDeq, hP, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1c0x1, hh, hloss, hmcap, hpe0x1, hpeq, hsc1x0, hsc1x1, hsf, hyd, hyy1, split2, split1]
  · linarith only [badI, hDeq, hP, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1c0x1, hh, hloss, hmcap, hpe0x1, hpeq, hsc1x0, hsc1x1, hsf, hyd, hyy1, split2]

private theorem step1one15 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1one16 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1one17 {a h o g g1 yd wp m yy zz e2 th k R x sc ep chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hres : -10 ≤ a + zz + 4 * sc) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step1one18 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hmcap, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1one19 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hmcap, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1one20 {o g g1 zd wp m zz e2 th k loss R fw x ep chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hchg : 0 ≤ chg) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hchg, hcr2x1, hdl, hep0, hg1c0x1, hloss, hmcap, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1one21 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchg : 0 ≤ chg) (hcr2x1 : g + zd ≤ wp) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hres : -10 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1one22 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1one23 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hmcap, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1one24 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1one25 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hmcap, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem leaf1_one_int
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
    (hres : -10 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 4 * H ∨ 6 * H ≤ 16 * az) :
    10000 * (g1 - R) ≤ 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) := by
  by_contra! bad
  have badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; omega
  rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · exact step1one0 badI hDeq hP hSeq hcf hchg hff hg1c0x1 hh hloss ho hpeq hres hsc0x1 hsf hyy1
    · exact step1one1 badI hDeq hP hSeq ha hcf hchg hff hg1c1x2 hh hloss hpeq hres hsc0x1 hsf hyy1
    · exact step1one2 badI hDeq hH hP hcf hchgLo hdl hep0 hg1c2x0 hg1c2x2 hloss hm ho hpeq hsc0x1 hsf
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1one3 badI hDeq hchg hcr0x0 hdl hep0 hg1c0x1 hloss hmcap hpe0x0 hpeq hsc1x1 hsf hwr hzd
        · exact step1one4 badI hDeq hSeq hchg hcr0x0 hff hg hg1c0x0 hg1c0x1 hh hloss hmcap hpe1x0 hpeq hres hsc1x1 hsf hwr hyy1 hzd
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1one5 badI hDeq hchg hcr0x0 hdl hep0 hg1c1x2 hloss hpe0x0 hpeq hsc1x0 hsc1x1 hsf hwr hzd
        · rcases hrg with hrg0x0 | hrg1x0
          · exact step1one6 badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hloss hpe1x0 hpeq hratio hrg0x0 hsc1x1 hsf hwr hzd
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step1one7 badI hDeq hSeq hVeq hcf hchg hcr0x0 hdeq hg1c1x0 hg1c1x2 hloss hmcap hmp hpb0x1 hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
            · exact step1one8 badI hDeq hSeq hVeq ha hcf hchg hcr0x0 hdeq hep0 hg1c1x0 hg1c1x1 hg1c1x2 hh hloss hmp hpb1x1 hpe1x0 hpeq hratio hrg1x0 hsc1x1 hsf hwr
            · exact step1one9 badI hDeq hSeq hVeq hcf hchg hcr0x0 hdeq hep0 hg1c1x0 hg1c1x2 hh hloss hmp hpb2x0 hpb2x1 hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1one10 badI hDeq hH hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hpe0x0 hpeq hsc1x1 hsf hwr hzd
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step1one11 badI hDeq hSeq ha hcf hchg hchgLo hcr0x0 hdeq hg1c2x0 hg1c2x1 hg1c2x2 hloss hmp hpb0x1 hpe1x0 hpeq hres hsc1x1 hsf hwr hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hff hdl hVeq hH hratio hyy0 hyy1 hep0 hep1 hsc1x0 hpb0x0 hcr0x1
          · exact step1one12 badI hDeq hH hSeq hcf hchgLo hcr0x0 hdeq hep0 hg1c2x0 hg1c2x1 hg1c2x2 hh hloss hmp hpb1x0 hpb1x1 hpe1x0 hpeq hres hsc1x1 hsf hwr ha ho hg hg1_0 hyd hzd hP hwp hm hmcap hff hdl hVeq hchg hratio hyy0 hyy1 hep1 hsc1x0 hcr0x1
          · exact step1one13 badI hDeq hH hcf hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hh hloss hmp hpb2x0 hpb2x1 hpeq hsc1x1 hsf hwr hzd
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
        · exact step1one14 badI hDeq hP hcf hchg hcr1x0 hdl hep0 hff hg1c0x1 hh hloss hmcap hpe0x1 hpeq hsc1x0 hsc1x1 hsf hyd hyy1
        · exact step1one15 badI hDeq hH ha hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hpe0x1 hsc1x0 hsf hwr hyd hyy1
        · exact step1one16 badI hDeq hH ha hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hpe0x1 hsc1x0 hsf hwr hyd hyy1
      · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
        · exact step1one17 badI hDeq hSeq ha hchg hcr1x0 hdl hep0 hff hg1c0x0 hg1c0x1 hh hmcap hpe1x0 hres hsf hwr hyd hyy1
        · exact step1one18 badI hDeq hH ha hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hmcap hpe1x0 hsf hwr hyd hyy1
        · exact step1one19 badI hDeq hH ha hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hmcap hpe1x0 hsf hwr hyd hyy1
    · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1one20 badI hDeq hchg hcr2x1 hdl hep0 hg1c0x1 hloss hmcap hpe0x0 hpeq hsc1x1 hsf hwr hzd
        · exact step1one21 badI hDeq hSeq hchg hcr2x1 hff hg1c0x0 hg1c0x1 hh hloss hmcap hpe1x0 hpeq hres hsc1x1 hsf hwp hwr hyy1 hzd
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1one22 badI hDeq hH ha hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hpe0x1 hsc1x0 hsf hwr hyd hyy1
        · exact step1one23 badI hDeq hH ha hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hmcap hpe1x0 hsf hwr hyd hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1one24 badI hDeq hH ha hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hpe0x1 hsc1x0 hsf hwr hyd hyy1
        · exact step1one25 badI hDeq hH ha hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hmcap hpe1x0 hsf hwr hyd hyy1


private theorem step1zero0 {a h o g1 P wp m yy zz e2 k loss R fw x ep chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step1zero1 {a h o g1 P wp m yy zz e2 k loss R fw x ep chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step1zero2 {o g1 P wp m zz e2 k loss R fw x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hH, hP, hcf, hchgLo, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hm, ho, hpeq, hsc0x1, hsf]

private theorem step1zero3 {o g1 P wp m zz e2 th k loss R fw x ep chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : -1 ≤ o) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) : False := by
  omega

private theorem step1zero4 {a h o g g1 wp m yy zz e2 th k loss R fw x ep chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step1zero5 {o g g1 P wp m zz e2 th k loss R fw x ep chg : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg : 0 ≤ g) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (ho : -1 ≤ o) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  rcases (show wp ≤ (0) ∨ (1) ≤ wp by omega) with split1|split1
  · linarith only [badI, hDeq, hP, hcf, hchg, hdl, hep0, hg, hg1c1x2, hloss, ho, hpe0x0, hpeq, hsc1x1, hsf, hwr, split1]
  · linarith only [badI, hDeq, hP, hcf, hchg, hdl, hep0, hg, hg1c1x2, hloss, ho, hpe0x0, hpeq, hsc1x1, hsf, hwr, split1]

private theorem step1zero6 {a o g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -11 ≤ a + zz + 4 * sc) (hrg0x0 : 16 * az ≤ 4 * H) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hpe1x0, hpeq, hratio, hres, hrg0x0, hsc1x1, hsf, hzd]

private theorem step1zero7 {o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc pb chg H az : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb0x1 : pb = 0) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, hcf, hchg, hcr0x0, hdeq, hg1c1x0, hg1c1x2, hloss, hmcap, hmp, hpb0x1, hpeq, hratio, hrg1x0, hsc1x1, hsf, hwr, hzd]

private theorem step1zero8 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - 1 - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, ha, hcf, hchg, hcr0x0, hdeq, hep0, hg1c1x0, hg1c1x1, hg1c1x2, hh, hloss, hmp, hpb1x1, hpe1x0, hpeq, hratio, hrg1x0, hsc1x1, hsf, hwr]

private theorem step1zero9 {h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - 1 - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h - 1) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1zero10 {a h o g1 yd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hm, hmcap, hpe1x0, hsf, hyd, hyy1]

private theorem step1zero11 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hmcap, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1zero12 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1zero13 {a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb0x1 : pb = 0) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (ha : 0 ≤ a) (hh : -1 ≤ h) (ho : -1 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hff : a + h = 2 * o + yy) (hres : -11 ≤ a + zz + 4 * sc) (hH : 16 ≤ H) (hyy0 : 0 ≤ yy) (hyy1 : yy ≤ 1) (hep1 : 2 * ep - m ≤ 1) (hsc1x0 : th ≤ 2 * m) (hpb0x0 : th - ep - h - 1 ≤ 0) (hcr0x1 : g + zd ≤ g1 + yd) : False := by
  rcases (show az - x ≤ (0) ∨ (1) ≤ az - x by omega) with split1|split1
  · linarith only [badI, hDeq, hSeq, hVeq, hcf, hchg, hchgLo, hcr0x0, hdeq, hdl, hep0, hg1c2x0, hg1c2x1, hg1c2x2, hloss, hmcap, hmp, hpb0x1, hpeq, hratio, hsc1x1, hsf, hwr, ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hff, hres, hH, hyy0, hyy1, hep1, hsc1x0, hpb0x0, hcr0x1, split1]
  · linarith only [badI, hDeq, hSeq, hVeq, hcf, hchg, hchgLo, hcr0x0, hdeq, hdl, hep0, hg1c2x0, hg1c2x1, hg1c2x2, hloss, hmcap, hmp, hpb0x1, hpeq, hratio, hsc1x1, hsf, hwr, ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hff, hres, hH, hyy0, hyy1, hep1, hsc1x0, hpb0x0, hcr0x1, split1]

private theorem step1zero14 {a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - 1 - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (ho : -1 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th) (hff : a + h = 2 * o + yy) (hres : -11 ≤ a + zz + 4 * sc) (hchg : 0 ≤ chg) (hyy0 : 0 ≤ yy) (hyy1 : yy ≤ 1) (hep1 : 2 * ep - m ≤ 1) (hsc1x0 : th ≤ 2 * m) (hpb1x0 : 0 ≤ th - ep - h - 1) (hcr0x1 : g + zd ≤ g1 + yd) : False := by
  rcases (show az - x ≤ (0) ∨ (1) ≤ az - x by omega) with split1|split1
  · linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hcf, hchgLo, hcr0x0, hdeq, hdl, hep0, hg1c2x0, hg1c2x1, hg1c2x2, hh, hloss, hmp, hpb1x1, hpe1x0, hpeq, hratio, hsc1x1, hsf, hwr, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hff, hres, hchg, hyy0, hyy1, hep1, hsc1x0, hpb1x0, hcr0x1, split1]
  · linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hcf, hchgLo, hcr0x0, hdeq, hdl, hep0, hg1c2x0, hg1c2x1, hg1c2x2, hh, hloss, hmp, hpb1x1, hpe1x0, hpeq, hratio, hsc1x1, hsf, hwr, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hff, hres, hchg, hyy0, hyy1, hep1, hsc1x0, hpb1x0, hcr0x1, split1]

private theorem step1zero15 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - 1 - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h - 1) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1zero16 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (ho : -1 ≤ o) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1zero17 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hmcap : m ≤ 2 * th) (ho : -1 ≤ o) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1zero18 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1zero19 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H : ℤ} (badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hmcap, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem leaf1_zero_int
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
    (hres : -11 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 4 * H ∨ 6 * H ≤ 16 * az) :
    10000 * (g1 - R) ≤ 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) := by
  by_contra! bad
  have badI : 3134 * k + 24330 * x + 7463 * zz + 2090 * chg + (16269) + 1 ≤ 10000 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; omega
  rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · exact step1zero0 badI hDeq hP ha hcf hchg hdl hep0 hff hg1c0x1 hh hloss hm hpeq hsc0x1 hsf hyy1
    · exact step1zero1 badI hDeq hP ha hcf hchg hdl hep0 hff hg1c1x2 hh hloss hm hpeq hsc0x1 hsf hyy1
    · exact step1zero2 badI hDeq hH hP hcf hchgLo hdl hep0 hg1c2x0 hg1c2x2 hloss hm ho hpeq hsc0x1 hsf
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact step1zero3 badI hDeq hP hcf hchg hdl hep0 hg1c0x1 hloss hm ho hpe0x0 hpeq hsc1x1 hsf
      · exact step1zero4 badI hDeq ha hchg hdl hep0 hff hg1c0x0 hg1c0x1 hh hloss hmcap hpe1x0 hpeq hsc1x1 hsf hwp hwr hyy1
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact step1zero5 badI hDeq hP hcf hchg hdl hep0 hg hg1c1x2 hloss ho hpe0x0 hpeq hsc1x1 hsf hwr
      · rcases hrg with hrg0x0 | hrg1x0
        · exact step1zero6 badI hDeq hH hSeq hVeq ha hchg hdeq hdl hep0 hg1c1x0 hg1c1x2 hloss hpe1x0 hpeq hratio hres hrg0x0 hsc1x1 hsf hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step1zero7 badI hDeq hSeq hVeq hcf hchg hcr0x0 hdeq hg1c1x0 hg1c1x2 hloss hmcap hmp hpb0x1 hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
            · exact step1zero8 badI hDeq hSeq hVeq ha hcf hchg hcr0x0 hdeq hep0 hg1c1x0 hg1c1x1 hg1c1x2 hh hloss hmp hpb1x1 hpe1x0 hpeq hratio hrg1x0 hsc1x1 hsf hwr
            · exact step1zero9 badI hDeq hSeq hVeq hcf hchg hcr0x0 hdeq hep0 hg1c1x0 hg1c1x2 hh hloss hmp hpb2x0 hpb2x1 hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
          · exact step1zero10 badI hDeq hH ha hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hm hmcap hpe1x0 hsf hyd hyy1
          · exact step1zero11 badI hDeq hH ha hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hmcap hpe1x0 hsf hwr hyd hyy1
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1zero12 badI hDeq hH hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hpe0x0 hpeq hsc1x1 hsf hwr hzd
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step1zero13 badI hDeq hSeq hVeq hcf hchg hchgLo hcr0x0 hdeq hdl hep0 hg1c2x0 hg1c2x1 hg1c2x2 hloss hmcap hmp hpb0x1 hpeq hratio hsc1x1 hsf hwr ha hh ho hg hg1_0 hyd hzd hP hwp hm hff hres hH hyy0 hyy1 hep1 hsc1x0 hpb0x0 hcr0x1
          · exact step1zero14 badI hDeq hH hSeq hVeq ha hcf hchgLo hcr0x0 hdeq hdl hep0 hg1c2x0 hg1c2x1 hg1c2x2 hh hloss hmp hpb1x1 hpe1x0 hpeq hratio hsc1x1 hsf hwr ho hg hg1_0 hyd hzd hP hwp hm hmcap hff hres hchg hyy0 hyy1 hep1 hsc1x0 hpb1x0 hcr0x1
          · exact step1zero15 badI hDeq hH hcf hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hh hloss hmp hpb2x0 hpb2x1 hpeq hsc1x1 hsf hwr hzd
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1zero16 badI hDeq hH hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
        · exact step1zero17 badI hDeq hH hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1zero18 badI hDeq hH ha hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hpe0x1 hsc1x0 hsf hwr hyd hyy1
        · exact step1zero19 badI hDeq hH ha hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hmcap hpe1x0 hsf hwr hyd hyy1

theorem TerminalPointRows.powerStep6416_1 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (az orderH charge : ℤ) (hH : 16 ≤ orderH)
    (ratioOrder : 4 * az = n.secondDenominator + 4 * n.terminalDenominator +
      3 * n.terminalVOrder - n.resultantDirection - n.finalSource)
    (chargeNonnegative : 0 ≤ charge) (chargeLower : n.secondNumerator - orderH ≤ charge)
    (g1ZeroOrH : n.secondNumerator ≤ 0 ∨ orderH ≤ n.secondNumerator)
    (g1HOr2H : n.secondNumerator ≤ orderH ∨ 2 * orderH ≤ n.secondNumerator)
    (ratioGap : 16 * az ≤ 4 * orderH ∨ 6 * orderH ≤ 16 * az) :
    10000 * (n.secondNumerator - n.firstDirection) ≤
      3134 * n.determinant + 24330 * n.terminalDenominator + 7463 * n.finalSource + 2090 * charge + k.lossPowerBonus6416_1 := by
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossPowerBonus6416_1, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := leaf1_exterior_int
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
    linarith only [hgoal]
  | high =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossPowerBonus6416_1, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := leaf1_high_int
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
    linarith only [hgoal]
  | exception =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossPowerBonus6416_1, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := leaf1_exception_int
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
    linarith only [hgoal]
  | three =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossPowerBonus6416_1, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := leaf1_three_int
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
    linarith only [hgoal]
  | one =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossPowerBonus6416_1, mul_one] at hsc hpe hpb ⊢
    have hgoal := leaf1_one_int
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
    linarith only [hgoal]
  | zero =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossPowerBonus6416_1, mul_one] at hsc hpe hpb ⊢
    have hgoal := leaf1_zero_int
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
    linarith only [hgoal]

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index

noncomputable def terminalLossPowerBonus6416_1 (D : KerD45Data) (x : L) : ℤ :=
  -18313 * alphaThreeCredit D x + 16269 * terminalSiteCredit (fun i => D.k i = 1) x +
    16269 * terminalSiteCredit (fun i => D.k i = 0) x

private theorem one_card_lossI (D : KerD45Data) :
    (@Finset.filter I (fun i : I => D.k i = 1) (fun _ => Classical.propDecidable _) Finset.univ).card = D.n1 := by
  unfold KerD45Data.n1
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

private theorem zero_card_lossI (D : KerD45Data) :
    (@Finset.filter I (fun i : I => D.k i = 0) (fun _ => Classical.propDecidable _) Finset.univ).card = D.n0 := by
  unfold KerD45Data.n0
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

theorem terminalLossPowerBonus6416_1_sum (D : KerD45Data) (cap : ∀ i, D.k i ≤ 3) (s : Finset L)
    (ht : alphaThreeSites D ⊆ s)
    (ho : terminalMarkedSites (fun i => D.k i = 1) ⊆ s)
    (hz : terminalMarkedSites (fun i => D.k i = 0) ⊆ s) :
    (∑ x ∈ s, terminalLossPowerBonus6416_1 D x) =
      -18313 * (D.n3 : ℤ) + 16269 * (D.n1 : ℤ) + 16269 * (D.n0 : ℤ) := by
  unfold terminalLossPowerBonus6416_1
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_three_credit D cap s ht, sum_terminalSiteCredit _ _ ho, sum_terminalSiteCredit _ _ hz,
    one_card_lossI, zero_card_lossI]

theorem site_lossPowerBonus6416_1 {D : KerD45Data} {z : L} {k : TerminalSiteKind}
    (atSite : TerminalSiteAt D z k) :
    k.lossPowerBonus6416_1 = terminalLossPowerBonus6416_1 D z := by
  have t := atSite.site_values.2.2
  unfold terminalLossPowerBonus6416_1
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

