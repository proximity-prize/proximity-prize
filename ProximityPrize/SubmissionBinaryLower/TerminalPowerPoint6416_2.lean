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

def TerminalSiteKind.lossPowerBonus6416_2 : TerminalSiteKind → ℤ
  | .three => -20515
  | .one => 20685
  | .zero => 47443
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

private theorem step1exterior0 {o g1 P wp m zz e2 k loss R fw x ep chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hdl, hep0, hg1c0x0, hg1c0x1, hloss, hm, ho, hpeq, hsc0x1, hsf]

private theorem step1exterior1 {o g1 P wp m zz e2 k loss R fw x ep chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  omega

private theorem step1exterior2 {g1 H : ℤ} (hH : 16 ≤ H) (hg1c2x0 : g1 = H) (hnear0x0 : g1 = 0) : False := by
  linarith only [hH, hg1c2x0, hnear0x0]

private theorem step1exterior3 {a o g1 zd wp m zz e2 k kr loss R fw x Vv sc ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway0x0, hchg, hdeq, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hm, hnear1x0, hpeq, hsc0x1, hsf, hzd]

private theorem step1exterior4 {o g1 yd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hm, hnear2x0, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step1exterior5 {o g1 P wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear3x0 : H ≤ lg) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, hcf, hchg, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hm, hnear3x0, ho, hpeq, hsc0x1, hsf]

private theorem step1exterior6 {o g1 P wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hH, hP, haway0x0, hcf, hchgLo, hdl, hep0, hg1c3x0, hg1c3x2, hloss, hm, ho, hpeq, hsc0x1, hsf]

private theorem step1exterior7 {o g g1 zd wp m zz e2 th k loss R fw x ep chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, haway0x0, hchg, hcr0x0, hdl, hep0, hg1c0x0, hg1c0x1, hloss, hmcap, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1exterior8 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1exterior9 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1_0 : 0 ≤ g1) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpe0x1 : ep ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step1exterior10 {o g g1 P wp m zz e2 k R x ep pb chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hm : 0 ≤ m) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb0x1 : pb = 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hdl, hep0, hg, hg1c0x0, hg1c0x1, hm, hmp, ho, hpb0x1, hsf]

private theorem step1exterior11 {h o g g1 P wp m zz e2 th k R x ep pb chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hm : 0 ≤ m) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hdl, hep0, hg1c0x0, hg1c0x1, hh, hm, hmp, ho, hpb1x1, hsf, hwr]

private theorem step1exterior12 {a h o g g1 yd P wp m yy zz e2 th k R x ep pb chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1_0 : 0 ≤ g1) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb2x0 : 0 ≤ th - ep - h) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  rcases (show g ≤ (0) ∨ (1) ≤ g by omega) with split2|split2
  · rcases (show pb ≤ (0) ∨ (1) ≤ pb by omega) with split1|split1
    · linarith only [badI, hDeq, haway0x0, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1_0, hg1c0x1, hh, hmp, ho, hpb2x0, hpb2x1, hpe1x0, hsf, hwr, hyd, hyy1, split2, split1]
    · linarith only [badI, hDeq, haway0x0, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1_0, hg1c0x1, hh, hmp, ho, hpb2x0, hpb2x1, hpe1x0, hsf, hwr, hyd, hyy1, split2, split1]
  · linarith only [badI, hDeq, haway0x0, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1_0, hg1c0x1, hh, hmp, ho, hpb2x0, hpb2x1, hpe1x0, hsf, hwr, hyd, hyy1, split2]

private theorem step1exterior13 {o g g1 zd wp m zz e2 th k loss R fw x ep chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, haway0x0, hchg, hcr2x1, hdl, hep0, hg1c0x0, hg1c0x1, hloss, hmcap, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1exterior14 {a h o g g1 zd wp m yy zz e2 th k loss R fw x ep chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1exterior15 {o g g1 zd wp m zz e2 th k loss R fw x ep chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x0 : th ≤ 2 * m) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1exterior16 {a h o g g1 zd wp m yy zz e2 th k kr R x Vv sc ep chg az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hh : 0 ≤ h) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  rcases (show a ≤ (1) ∨ (2) ≤ a by omega) with split3|split3
  · rcases (show (2 * m) - (th) ≤ (2) ∨ (3) ≤ (2 * m) - (th) by omega) with split2|split2
    · rcases (show x ≤ (-1) ∨ (0) ≤ x by omega) with split1|split1
      · linarith only [badI, hDeq, hSeq, hVeq, haway0x0, hchg, hcr0x0, hdeq, hdl, hep0, hff, hg, hg1c1x0, hg1c1x1, hh, hmcap, hpe1x0, hratio, hsc1x0, hsf, hwr, hyy1, hzd, split3, split2, split1]
      · linarith only [badI, hDeq, hSeq, hVeq, haway0x0, hchg, hcr0x0, hdeq, hdl, hep0, hff, hg, hg1c1x0, hg1c1x1, hh, hmcap, hpe1x0, hratio, hsc1x0, hsf, hwr, hyy1, hzd, split3, split2, split1]
    · linarith only [badI, hDeq, hSeq, hVeq, haway0x0, hchg, hcr0x0, hdeq, hdl, hep0, hff, hg, hg1c1x0, hg1c1x1, hh, hmcap, hpe1x0, hratio, hsc1x0, hsf, hwr, hyy1, hzd, split3, split2]
  · rcases (show x ≤ (0) ∨ (1) ≤ x by omega) with split2|split2
    · rcases (show az ≤ (0) ∨ (1) ≤ az by omega) with split1|split1
      · linarith only [badI, hDeq, hSeq, hVeq, haway0x0, hchg, hcr0x0, hdeq, hdl, hep0, hff, hg, hg1c1x0, hg1c1x1, hh, hmcap, hpe1x0, hratio, hsc1x0, hsf, hwr, hyy1, hzd, split3, split2, split1]
      · linarith only [badI, hDeq, hSeq, hVeq, haway0x0, hchg, hcr0x0, hdeq, hdl, hep0, hff, hg, hg1c1x0, hg1c1x1, hh, hmcap, hpe1x0, hratio, hsc1x0, hsf, hwr, hyy1, hzd, split3, split2, split1]
    · linarith only [badI, hDeq, hSeq, hVeq, haway0x0, hchg, hcr0x0, hdeq, hdl, hep0, hff, hg, hg1c1x0, hg1c1x1, hh, hmcap, hpe1x0, hratio, hsc1x0, hsf, hwr, hyy1, hzd, split3, split2]

private theorem step1exterior17 {a h o g g1 yd P wp m yy zz e2 th k R x ep chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1_0 : 0 ≤ g1) (hg1c1x1 : zz = 1) (hh : 0 ≤ h) (hpe0x0 : ep ≤ th - m) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step1exterior18 {o g g1 P wp m zz e2 k R x ep pb chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg : 0 ≤ g) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hm : 0 ≤ m) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb0x1 : pb = 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hdl, hep0, hg, hg1c1x0, hg1c1x1, hm, hmp, ho, hpb0x1, hsf]

private theorem step1exterior19 {h o g g1 P wp m zz e2 th k R x ep pb chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hh : 0 ≤ h) (hm : 0 ≤ m) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hdl, hep0, hg1c1x0, hg1c1x1, hh, hm, hmp, ho, hpb1x1, hsf, hwr]

private theorem step1exterior20 {a h o g g1 P wp m yy zz e2 th k R x ep pb chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hh : 0 ≤ h) (hmp : g - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step1exterior21 {o g g1 zd wp m zz e2 th k loss R fw x ep chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x0 : th ≤ 2 * m) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1exterior22 {a h o g g1 zd wp m yy zz e2 th k kr R x Vv sc ep chg az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr2x1 : g + zd ≤ wp) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hh : 0 ≤ h) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  rcases (show a ≤ (1) ∨ (2) ≤ a by omega) with split3|split3
  · rcases (show o ≤ (0) ∨ (1) ≤ o by omega) with split2|split2
    · rcases (show x ≤ (-1) ∨ (0) ≤ x by omega) with split1|split1
      · linarith only [badI, hDeq, hSeq, hVeq, haway0x0, hchg, hcr2x1, hdeq, hdl, hep0, hff, hg1c1x0, hg1c1x1, hh, hmcap, hpe1x0, hratio, hsc1x0, hsf, hwp, hwr, hyy1, hzd, split3, split2, split1]
      · linarith only [badI, hDeq, hSeq, hVeq, haway0x0, hchg, hcr2x1, hdeq, hdl, hep0, hff, hg1c1x0, hg1c1x1, hh, hmcap, hpe1x0, hratio, hsc1x0, hsf, hwp, hwr, hyy1, hzd, split3, split2, split1]
    · linarith only [badI, hDeq, hSeq, hVeq, haway0x0, hchg, hcr2x1, hdeq, hdl, hep0, hff, hg1c1x0, hg1c1x1, hh, hmcap, hpe1x0, hratio, hsc1x0, hsf, hwp, hwr, hyy1, hzd, split3, split2]
  · rcases (show az ≤ (0) ∨ (1) ≤ az by omega) with split2|split2
    · rcases (show (wp) - (g + zd) ≤ (0) ∨ (1) ≤ (wp) - (g + zd) by omega) with split1|split1
      · linarith only [badI, hDeq, hSeq, hVeq, haway0x0, hchg, hcr2x1, hdeq, hdl, hep0, hff, hg1c1x0, hg1c1x1, hh, hmcap, hpe1x0, hratio, hsc1x0, hsf, hwp, hwr, hyy1, hzd, split3, split2, split1]
      · linarith only [badI, hDeq, hSeq, hVeq, haway0x0, hchg, hcr2x1, hdeq, hdl, hep0, hff, hg1c1x0, hg1c1x1, hh, hmcap, hpe1x0, hratio, hsc1x0, hsf, hwp, hwr, hyy1, hzd, split3, split2, split1]
    · rcases (show e2 ≤ (0) ∨ (1) ≤ e2 by omega) with split1|split1
      · linarith only [badI, hDeq, hSeq, hVeq, haway0x0, hchg, hcr2x1, hdeq, hdl, hep0, hff, hg1c1x0, hg1c1x1, hh, hmcap, hpe1x0, hratio, hsc1x0, hsf, hwp, hwr, hyy1, hzd, split3, split2, split1]
      · linarith only [badI, hDeq, hSeq, hVeq, haway0x0, hchg, hcr2x1, hdeq, hdl, hep0, hff, hg1c1x0, hg1c1x1, hh, hmcap, hpe1x0, hratio, hsc1x0, hsf, hwp, hwr, hyy1, hzd, split3, split2, split1]

private theorem step1exterior23 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway0x0, hchg, hcr0x0, hdeq, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hnear1x0, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1exterior24 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg0x0 : 16 * az ≤ 5 * H) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway0x0, hchg, hcr0x0, hdeq, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hpe1x0, hpeq, hratio, hrg0x0, hsc1x1, hsf, hwr, hzd]

private theorem step1exterior25 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hg1c2x0 : g1 = H) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway0x0, hcf, hchg, hdeq, hg1c2x0, hg1c2x1, hg1c2x2, hloss, hmcap, hmp, hpb0x1, hpe1x0, hpeq, hratio, hrg1x0, hsc1x1, hsf, hwr]

private theorem step1exterior26 {h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway0x0, hcf, hchg, hcr0x0, hdeq, hep0, hg1c2x0, hg1c2x2, hh, hloss, hmcap, hmp, hpb1x1, hpeq, hratio, hrg1x0, hsc1x1, hsf, hwr, hzd]

private theorem step1exterior27 {h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1exterior28 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : g1 = H) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1exterior29 {o g g1 yd zd P wp m zz e2 k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 0) (hm : 0 ≤ m) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb0x1 : pb = 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchg, hcr1x0, hcr1x1, hdl, hep0, hg1c2x0, hg1c2x1, hg1c2x2, hm, hmp, ho, hpb0x1, hsf, hyd]

private theorem step1exterior30 {a h o g g1 yd P wp m yy zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hmcap, hmp, ho, hpb1x1, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1exterior31 {a h o g g1 yd P wp m yy zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hmcap, hmp, ho, hpb2x1, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1exterior32 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : g1 = H) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1exterior33 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1, hzd]

private theorem step1exterior34 {a h o g1 yd wp m yy zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpe0x1 : ep ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hloss, hnear2x0, ho, hpe0x0, hpe0x1, hpeq, hsc1x1, hsf, hyd, hyy1]

private theorem step1exterior35 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear3x0 : H ≤ lg) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hchg, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hnear3x0, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1exterior36 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hcr0x0, hdl, hep0, hg1c3x0, hg1c3x2, hloss, hmcap, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1exterior37 {o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb0x1 : pb = 0) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchgLo, hcr0x0, hdl, hep0, hg1c3x0, hg1c3x2, hloss, hmcap, hmp, hpb0x1, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1exterior38 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchgLo, hcr0x0, hdl, hep0, hg1c3x0, hg1c3x2, hh, hloss, hmcap, hmp, hpb1x1, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1exterior39 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchgLo, hcr0x0, hdl, hep0, hg1c3x0, hg1c3x2, hh, hloss, hmcap, hmp, hpb2x1, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1exterior40 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x1 : zd = 0) (hg1c3x2 : zz = 0) (hh : 0 ≤ h) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c3x0, hg1c3x1, hg1c3x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1exterior41 {o g g1 yd P wp m zz e2 k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg : 0 ≤ g) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hm : 0 ≤ m) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb0x1 : pb = 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchgLo, hcr1x0, hdl, hep0, hg, hg1c3x0, hg1c3x2, hm, hmp, ho, hpb0x1, hsf, hyd]

private theorem step1exterior42 {a h o g g1 yd P wp m yy zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hh : 0 ≤ h) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchgLo, hcr1x0, hdl, hep0, hff, hg1c3x0, hg1c3x2, hh, hmcap, hmp, ho, hpb1x1, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1exterior43 {a h o g g1 yd P wp m yy zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hh : 0 ≤ h) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchgLo, hcr1x0, hdl, hep0, hff, hg1c3x0, hg1c3x2, hh, hmcap, hmp, ho, hpb2x1, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1exterior44 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x1 : zd = 0) (hg1c3x2 : zz = 0) (hh : 0 ≤ h) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c3x0, hg1c3x1, hg1c3x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1exterior45 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hh : 0 ≤ h) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c3x0, hg1c3x2, hh, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1, hzd]

private theorem step1exterior46 {o g1 zd wp zz e2 k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway1x0, hchg, hdeq, hg1c0x0, hg1c0x1, hlo, hloss, ho, hpeq, hratio, hsc0x1, hsf, hwp]

private theorem step1exterior47 {a h o g1 zd wp m yy zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway1x0, hchg, hdeq, hep0, hff, hg1c0x0, hg1c0x1, hh, hlo, hm, ho, hpe0x1, hratio, hsf, hwp, hyy1]

private theorem step1exterior48 {a h o g g1 zd wp m yy zz e2 th k kr R x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway1x0, hchg, hcr0x0, hdeq, hdl, hep0, hff, hg1c0x0, hg1c0x1, hh, hlo, hmcap, hpe1x0, hratio, hsf, hwp, hwr, hyy1, hzd]

private theorem step1exterior49 {o g g1 zd P wp zz e2 k kr R x Vv sc pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hlo : -H ≤ 4 * lg) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb0x1 : pb = 0) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway1x0, hcf, hchg, hdeq, hg, hg1c0x0, hg1c0x1, hlo, hmp, ho, hpb0x1, hratio, hsf, hwp]

private theorem step1exterior50 {a h o g g1 zd P wp m yy zz e2 th k kr R x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway1x0, hcf, hchg, hdeq, hep0, hff, hg1c0x0, hg1c0x1, hh, hlo, hmcap, hmp, ho, hpb1x1, hpe1x0, hratio, hsf, hwp, hwr, hyy1]

private theorem step1exterior51 {h o g g1 zd P wp m zz e2 th k kr R x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway1x0, hcf, hchg, hdeq, hep0, hg1c0x0, hg1c0x1, hh, hlo, hm, hmp, ho, hpb2x1, hratio, hsf, hwp, hwr]

private theorem step1exterior52 {a h o g g1 zd wp m yy zz e2 th k kr R x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hcr2x1 : g + zd ≤ wp) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway1x0, hchg, hcr2x1, hdeq, hdl, hep0, hff, hg1c0x0, hg1c0x1, hh, hlo, hmcap, hpe1x0, hratio, hsf, hwp, hwr, hyy1, hzd]

private theorem step1exterior53 {o g1 zd P wp zz e2 k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hH, hP, hSeq, hVeq, haway1x0, hcf, hchg, hdeq, hg1c1x0, hg1c1x1, hlo, hloss, ho, hpeq, hratio, hsc0x1, hsf]

private theorem step1exterior54 {o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway1x0, hchg, hcr0x0, hdeq, hep0, hg1c1x0, hg1c1x1, hlo, hloss, hmcap, hpe0x0, hpeq, hratio, hsc1x1, hsf, hwr, hzd]

private theorem step1exterior55 {a h o g g1 zd wp m yy zz e2 th k kr R x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  rcases (show e2 ≤ (0) ∨ (1) ≤ e2 by omega) with split1|split1
  · linarith only [badI, hDeq, hH, hSeq, hVeq, haway1x0, hchg, hcr0x0, hdeq, hdl, hep0, hff, hg, hg1c1x0, hg1c1x1, hh, hlo, hmcap, hpe1x0, hratio, hsf, hwr, hyy1, hzd, split1]
  · linarith only [badI, hDeq, hH, hSeq, hVeq, haway1x0, hchg, hcr0x0, hdeq, hdl, hep0, hff, hg, hg1c1x0, hg1c1x1, hh, hlo, hmcap, hpe1x0, hratio, hsf, hwr, hyy1, hzd, split1]

private theorem step1exterior56 {a h o g1 zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpe0x1 : ep ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hP, hSeq, hVeq, haway1x0, hcf, hchg, hdeq, hep0, hff, hg1c1x0, hg1c1x1, hh, hlo, hloss, ho, hpe0x0, hpe0x1, hpeq, hratio, hsc1x1, hsf, hyy1]

private theorem step1exterior57 {o g g1 zd P wp m zz e2 k kr R x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg : 0 ≤ g) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb0x1 : pb = 0) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, hSeq, hVeq, haway1x0, hcf, hchg, hdeq, hdl, hep0, hg, hg1c1x0, hg1c1x1, hlo, hm, hmp, ho, hpb0x1, hratio, hsf]

private theorem step1exterior58 {h o g g1 zd P wp m zz e2 th k kr R x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hP, hSeq, hVeq, haway1x0, hcf, hchg, hdeq, hdl, hep0, hg1c1x0, hg1c1x1, hh, hlo, hm, hmp, ho, hpb1x1, hratio, hsf, hwr]

private theorem step1exterior59 {a h o g g1 zd P wp m yy zz e2 th k kr R x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hP, hSeq, hVeq, haway1x0, hcf, hchg, hdeq, hep0, hff, hg, hg1c1x0, hg1c1x1, hh, hlo, hmcap, hmp, hpb2x1, hpe1x0, hratio, hsf, hwr, hyy1]

private theorem step1exterior60 {a h o g g1 zd wp m yy zz e2 th k kr R x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hcr2x1 : g + zd ≤ wp) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  rcases (show e2 ≤ (0) ∨ (1) ≤ e2 by omega) with split1|split1
  · linarith only [badI, hDeq, hH, hSeq, hVeq, haway1x0, hchg, hcr2x1, hdeq, hdl, hep0, hff, hg, hg1c1x0, hg1c1x1, hh, hlo, hmcap, hpe1x0, hratio, hsf, hwr, hyy1, hzd, split1]
  · linarith only [badI, hDeq, hH, hSeq, hVeq, haway1x0, hchg, hcr2x1, hdeq, hdl, hep0, hff, hg, hg1c1x0, hg1c1x1, hh, hlo, hmcap, hpe1x0, hratio, hsf, hwr, hyy1, hzd, split1]

private theorem step1exterior61 {o g1 zd P wp zz e2 k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hH, hP, hSeq, hVeq, haway1x0, hcf, hchg, hdeq, hg1c2x0, hg1c2x2, hlo, hloss, ho, hpeq, hratio, hsc0x1, hsf]

private theorem step1exterior62 {o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway1x0, hchg, hcr0x0, hdeq, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, hpe0x0, hpeq, hratio, hsc1x1, hsf, hwr, hzd]

private theorem step1exterior63 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (heven0x0 : 16 * az ≤ 5 * H) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hchg, hcr0x0, hdeq, hdl, hep0, heven0x0, hg1c2x0, hg1c2x2, hlo, hloss, hpe1x0, hpeq, hratio, hsc1x1, hsf, hwr, hzd]

private theorem step1exterior64 {o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (heven1x0 : 7 * H ≤ 16 * az) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb0x1 : pb = 0) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, hcf, hchg, hcr0x0, hdeq, heven1x0, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, hmp, hpb0x1, hpeq, hratio, hsc1x1, hsf, hwr, hzd]

private theorem step1exterior65 {h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (heven1x0 : 7 * H ≤ 16 * az) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, hcf, hchg, hcr0x0, hdeq, hep0, heven1x0, hg1c2x0, hg1c2x2, hh, hlo, hloss, hmcap, hmp, hpb1x1, hpeq, hratio, hsc1x1, hsf, hwr, hzd]

private theorem step1exterior66 {h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (heven1x0 : 7 * H ≤ 16 * az) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, hcf, hchg, hcr0x0, hdeq, hep0, heven1x0, hg1c2x0, hg1c2x2, hh, hlo, hloss, hmcap, hmp, hpb2x1, hpeq, hratio, hsc1x1, hsf, hwr, hzd]

private theorem step1exterior67 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (heven2x0 : 0 ≤ lg) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg0x0 : 16 * az ≤ 5 * H) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hchg, hcr0x0, hdeq, hdl, hep0, heven2x0, hg1c2x0, hg1c2x2, hloss, hpe1x0, hpeq, hratio, hrg0x0, hsc1x1, hsf, hwr, hzd]

private theorem step1exterior68 {o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (heven2x0 : 0 ≤ lg) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb0x1 : pb = 0) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, hcf, hchg, hcr0x0, hdeq, heven2x0, hg1c2x0, hg1c2x2, hloss, hmcap, hmp, hpb0x1, hpeq, hratio, hrg1x0, hsc1x1, hsf, hwr, hzd]

private theorem step1exterior69 {h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (heven2x0 : 0 ≤ lg) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb1x0 : 0 ≤ th - ep - h) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, hcf, hchg, hcr0x0, hdeq, hep0, heven2x0, hg1c2x0, hg1c2x2, hh, hloss, hmp, hpb1x0, hpb1x1, hpeq, hratio, hrg1x0, hsc1x1, hsf, hwr, hzd]

private theorem step1exterior70 {h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (heven2x0 : 0 ≤ lg) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1exterior71 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : g1 = H) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1exterior72 {o g g1 yd zd P wp m zz e2 k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 0) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb0x1 : pb = 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hcf, hchg, hcr1x0, hcr1x1, hdl, hep0, hg1c2x0, hg1c2x1, hg1c2x2, hlo, hm, hmp, ho, hpb0x1, hsf, hyd]

private theorem step1exterior73 {a h o g g1 yd P wp m yy zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hlo, hmcap, hmp, ho, hpb1x1, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1exterior74 {a h o g g1 yd P wp m yy zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hlo, hmcap, hmp, ho, hpb2x1, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1exterior75 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : g1 = H) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1exterior76 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hlo, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1, hzd]

private theorem step1exterior77 {o g1 P wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hH, hP, hcf, hchgLo, hdl, hep0, hg1c3x0, hg1c3x2, hlo, hloss, hm, ho, hpeq, hsc0x1, hsf]

private theorem step1exterior78 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr0x0, hdl, hep0, hg1c3x0, hg1c3x2, hlo, hloss, hmcap, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1exterior79 {o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb0x1 : pb = 0) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hcf, hchgLo, hcr0x0, hdl, hep0, hg1c3x0, hg1c3x2, hlo, hloss, hmcap, hmp, hpb0x1, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1exterior80 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hcf, hchgLo, hcr0x0, hdl, hep0, hg1c3x0, hg1c3x2, hh, hlo, hloss, hmcap, hmp, hpb1x1, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1exterior81 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1exterior82 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x1 : zd = 0) (hg1c3x2 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c3x0, hg1c3x1, hg1c3x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1exterior83 {o g g1 yd P wp m zz e2 k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg : 0 ≤ g) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb0x1 : pb = 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hcf, hchgLo, hcr1x0, hdl, hep0, hg, hg1c3x0, hg1c3x2, hlo, hm, hmp, ho, hpb0x1, hsf, hyd]

private theorem step1exterior84 {a h o g g1 yd P wp m yy zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hcf, hchgLo, hcr1x0, hdl, hep0, hff, hg1c3x0, hg1c3x2, hh, hlo, hmcap, hmp, ho, hpb1x1, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1exterior85 {a h o g g1 yd P wp m yy zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hcf, hchgLo, hcr1x0, hdl, hep0, hff, hg1c3x0, hg1c3x2, hh, hlo, hmcap, hmp, ho, hpb2x1, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1exterior86 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x1 : zd = 0) (hg1c3x2 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c3x0, hg1c3x1, hg1c3x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1exterior87 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c3x0, hg1c3x2, hh, hlo, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1, hzd]

private theorem step1exterior88 {o g1 zd wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (ho : 0 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway2x0, hchg, hdeq, hdl, hep0, hg1c0x0, hg1c0x1, hlo, hm, ho, hratio, hsf, hwp]

private theorem step1exterior89 {o g1 zd P wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (ho : 0 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hH, hP, hSeq, hVeq, haway2x0, hcf, hchg, hdeq, hdl, hep0, hg1c1x0, hg1c1x1, hlo, hm, ho, hratio, hsf]

private theorem step1exterior90 {o g1 zd P wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (ho : 0 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hH, hP, hSeq, hVeq, haway2x0, hcf, hchg, hdeq, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hm, ho, hratio, hsf]

private theorem step1exterior91 {o g1 zd P wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (ho : 0 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hH, hP, hSeq, hVeq, haway2x0, hcf, hchgLo, hdeq, hdl, hep0, hg1c3x0, hg1c3x2, hlo, hm, ho, hratio, hsf]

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
    (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 0 ∧ zz = 1) ∨ (g1 = H ∧ zd = 0 ∧ zz = 0) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 0)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az)
    (lg : ℤ) (hlo : -H ≤ 4 * lg)
    (heven : 16 * az ≤ 5 * H ∨ 7 * H ≤ 16 * az ∨ 0 ≤ lg)
    (haway : 0 ≤ lg ∨ H ≤ 4 * (4 * az - zd) ∨ 4 * (4 * az - zd) ≤ -H)
    (hnear : g1 = 0 ∨ 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H ∨ 4 * (g1 + yd - wp) ≤ 3 * H ∨ H ≤ lg) :
    10000 * (g1 - R) ≤ 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) := by
  by_contra! bad
  have badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; omega
  rcases haway with haway0x0 | haway1x0 | haway2x0
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩ | ⟨hg1c3x0,hg1c3x1,hg1c3x2⟩
      · exact step1exterior0 badI hDeq hP haway0x0 hcf hchg hdl hep0 hg1c0x0 hg1c0x1 hloss hm ho hpeq hsc0x1 hsf
      · exact step1exterior1 badI hDeq hP haway0x0 hcf hchg hdl hep0 hg1c1x0 hg1c1x1 hloss hm ho hpeq hsc0x1 hsf
      · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
        · exact step1exterior2 hH hg1c2x0 hnear0x0
        · exact step1exterior3 badI hDeq hH hSeq hVeq ha haway0x0 hchg hdeq hdl hep0 hg1c2x0 hg1c2x2 hloss hm hnear1x0 hpeq hsc0x1 hsf hzd
        · exact step1exterior4 badI hDeq hH haway0x0 hchg hdl hep0 hg1c2x0 hg1c2x2 hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
        · exact step1exterior5 badI hDeq hP hcf hchg hdl hep0 hg1c2x0 hg1c2x2 hloss hm hnear3x0 ho hpeq hsc0x1 hsf
      · exact step1exterior6 badI hDeq hH hP haway0x0 hcf hchgLo hdl hep0 hg1c3x0 hg1c3x2 hloss hm ho hpeq hsc0x1 hsf
    · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩ | ⟨hg1c3x0,hg1c3x1,hg1c3x2⟩
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1exterior7 badI hDeq haway0x0 hchg hcr0x0 hdl hep0 hg1c0x0 hg1c0x1 hloss hmcap hpe0x0 hpeq hsc1x1 hsf hwr hzd
          · exact step1exterior8 badI hDeq haway0x0 hchg hcr0x0 hdl hep0 hff hg hg1c0x0 hg1c0x1 hh hloss hmcap hpe1x0 hpeq hsc1x1 hsf hwr hyy1 hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1exterior9 badI hDeq haway0x0 hchg hcr1x0 hdl hep0 hff hg1_0 hg1c0x1 hh hloss ho hpe0x0 hpe0x1 hpeq hsc1x1 hsf hyd hyy1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step1exterior10 badI hDeq hP haway0x0 hcf hchg hdl hep0 hg hg1c0x0 hg1c0x1 hm hmp ho hpb0x1 hsf
            · exact step1exterior11 badI hDeq hP haway0x0 hcf hchg hdl hep0 hg1c0x0 hg1c0x1 hh hm hmp ho hpb1x1 hsf hwr
            · exact step1exterior12 badI hDeq haway0x0 hcf hchg hcr1x0 hdl hep0 hff hg1_0 hg1c0x1 hh hmp ho hpb2x0 hpb2x1 hpe1x0 hsf hwr hyd hyy1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1exterior13 badI hDeq haway0x0 hchg hcr2x1 hdl hep0 hg1c0x0 hg1c0x1 hloss hmcap hpe0x0 hpeq hsc1x1 hsf hwr hzd
          · exact step1exterior14 badI hDeq haway0x0 hchg hcr2x1 hdl hep0 hff hg1c0x0 hg1c0x1 hh hloss hmcap hpe1x0 hpeq hsc1x1 hsf hwp hwr hyy1 hzd
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1exterior15 badI hDeq haway0x0 hchg hcr0x0 hdl hep0 hg1c1x0 hg1c1x1 hloss hpe0x0 hpeq hsc1x0 hsc1x1 hsf hwr hzd
          · exact step1exterior16 badI hDeq hSeq hVeq haway0x0 hchg hcr0x0 hdeq hdl hep0 hff hg hg1c1x0 hg1c1x1 hh hmcap hpe1x0 hratio hsc1x0 hsf hwr hyy1 hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1exterior17 badI hDeq hP haway0x0 hcf hchg hcr1x0 hdl hep0 hff hg1_0 hg1c1x1 hh hpe0x0 hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step1exterior18 badI hDeq hP haway0x0 hcf hchg hdl hep0 hg hg1c1x0 hg1c1x1 hm hmp ho hpb0x1 hsf
            · exact step1exterior19 badI hDeq hP haway0x0 hcf hchg hdl hep0 hg1c1x0 hg1c1x1 hh hm hmp ho hpb1x1 hsf hwr
            · exact step1exterior20 badI hDeq hP haway0x0 hcf hchg hdl hep0 hff hg1c1x0 hg1c1x1 hh hmp hpb2x0 hpb2x1 hpe1x0 hsc1x0 hsf hwr hyy1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1exterior21 badI hDeq haway0x0 hchg hcr2x1 hdl hep0 hg1c1x0 hg1c1x1 hloss hpe0x0 hpeq hsc1x0 hsc1x1 hsf hwr hzd
          · exact step1exterior22 badI hDeq hSeq hVeq haway0x0 hchg hcr2x1 hdeq hdl hep0 hff hg1c1x0 hg1c1x1 hh hmcap hpe1x0 hratio hsc1x0 hsf hwp hwr hyy1 hzd
      · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
        · exact step1exterior2 hH hg1c2x0 hnear0x0
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step1exterior23 badI hDeq hH hSeq hVeq ha haway0x0 hchg hcr0x0 hdeq hdl hep0 hg1c2x0 hg1c2x2 hloss hnear1x0 hpe0x0 hpeq hsc1x1 hsf hwr hzd
            · rcases hrg with hrg0x0 | hrg1x0
              · exact step1exterior24 badI hDeq hH hSeq hVeq ha haway0x0 hchg hcr0x0 hdeq hdl hep0 hg1c2x0 hg1c2x2 hloss hpe1x0 hpeq hratio hrg0x0 hsc1x1 hsf hwr hzd
              · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
                · exact step1exterior25 badI hDeq hH hSeq hVeq ha haway0x0 hcf hchg hdeq hg1c2x0 hg1c2x1 hg1c2x2 hloss hmcap hmp hpb0x1 hpe1x0 hpeq hratio hrg1x0 hsc1x1 hsf hwr
                · exact step1exterior26 badI hDeq hH hSeq hVeq haway0x0 hcf hchg hcr0x0 hdeq hep0 hg1c2x0 hg1c2x2 hh hloss hmcap hmp hpb1x1 hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
                · exact step1exterior27 badI hDeq hSeq hVeq haway0x0 hcf hchg hcr0x0 hdeq hdl hep0 hg1c2x0 hg1c2x2 hh hloss hmp hpb2x0 hpb2x1 hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step1exterior28 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
              · exact step1exterior29 badI hDeq hH haway0x0 hcf hchg hcr1x0 hcr1x1 hdl hep0 hg1c2x0 hg1c2x1 hg1c2x2 hm hmp ho hpb0x1 hsf hyd
              · exact step1exterior30 badI hDeq hH haway0x0 hcf hchg hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hmcap hmp ho hpb1x1 hpe1x0 hsf hwr hyd hyy1
              · exact step1exterior31 badI hDeq hH haway0x0 hcf hchg hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hmcap hmp ho hpb2x1 hpe1x0 hsf hwr hyd hyy1
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step1exterior32 badI hDeq hH haway0x0 hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step1exterior33 badI hDeq hH haway0x0 hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1 hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1exterior34 badI hDeq hH haway0x0 hchg hdl hep0 hff hg1c2x0 hg1c2x2 hh hloss hnear2x0 ho hpe0x0 hpe0x1 hpeq hsc1x1 hsf hyd hyy1
          · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
            · rcases hrg with hrg0x0 | hrg1x0
              · exact step1exterior24 badI hDeq hH hSeq hVeq ha haway0x0 hchg hcr0x0 hdeq hdl hep0 hg1c2x0 hg1c2x2 hloss hpe1x0 hpeq hratio hrg0x0 hsc1x1 hsf hwr hzd
              · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
                · exact step1exterior25 badI hDeq hH hSeq hVeq ha haway0x0 hcf hchg hdeq hg1c2x0 hg1c2x1 hg1c2x2 hloss hmcap hmp hpb0x1 hpe1x0 hpeq hratio hrg1x0 hsc1x1 hsf hwr
                · exact step1exterior26 badI hDeq hH hSeq hVeq haway0x0 hcf hchg hcr0x0 hdeq hep0 hg1c2x0 hg1c2x2 hh hloss hmcap hmp hpb1x1 hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
                · exact step1exterior27 badI hDeq hSeq hVeq haway0x0 hcf hchg hcr0x0 hdeq hdl hep0 hg1c2x0 hg1c2x2 hh hloss hmp hpb2x0 hpb2x1 hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
            · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
              · exact step1exterior29 badI hDeq hH haway0x0 hcf hchg hcr1x0 hcr1x1 hdl hep0 hg1c2x0 hg1c2x1 hg1c2x2 hm hmp ho hpb0x1 hsf hyd
              · exact step1exterior30 badI hDeq hH haway0x0 hcf hchg hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hmcap hmp ho hpb1x1 hpe1x0 hsf hwr hyd hyy1
              · exact step1exterior31 badI hDeq hH haway0x0 hcf hchg hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hmcap hmp ho hpb2x1 hpe1x0 hsf hwr hyd hyy1
            · exact step1exterior33 badI hDeq hH haway0x0 hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1 hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step1exterior35 badI hDeq hchg hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hnear3x0 hpe0x0 hpeq hsc1x1 hsf hwr hzd
            · rcases hrg with hrg0x0 | hrg1x0
              · exact step1exterior24 badI hDeq hH hSeq hVeq ha haway0x0 hchg hcr0x0 hdeq hdl hep0 hg1c2x0 hg1c2x2 hloss hpe1x0 hpeq hratio hrg0x0 hsc1x1 hsf hwr hzd
              · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
                · exact step1exterior25 badI hDeq hH hSeq hVeq ha haway0x0 hcf hchg hdeq hg1c2x0 hg1c2x1 hg1c2x2 hloss hmcap hmp hpb0x1 hpe1x0 hpeq hratio hrg1x0 hsc1x1 hsf hwr
                · exact step1exterior26 badI hDeq hH hSeq hVeq haway0x0 hcf hchg hcr0x0 hdeq hep0 hg1c2x0 hg1c2x2 hh hloss hmcap hmp hpb1x1 hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
                · exact step1exterior27 badI hDeq hSeq hVeq haway0x0 hcf hchg hcr0x0 hdeq hdl hep0 hg1c2x0 hg1c2x2 hh hloss hmp hpb2x0 hpb2x1 hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step1exterior28 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
              · exact step1exterior29 badI hDeq hH haway0x0 hcf hchg hcr1x0 hcr1x1 hdl hep0 hg1c2x0 hg1c2x1 hg1c2x2 hm hmp ho hpb0x1 hsf hyd
              · exact step1exterior30 badI hDeq hH haway0x0 hcf hchg hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hmcap hmp ho hpb1x1 hpe1x0 hsf hwr hyd hyy1
              · exact step1exterior31 badI hDeq hH haway0x0 hcf hchg hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hmcap hmp ho hpb2x1 hpe1x0 hsf hwr hyd hyy1
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step1exterior32 badI hDeq hH haway0x0 hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step1exterior33 badI hDeq hH haway0x0 hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1 hzd
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1exterior36 badI hDeq hH haway0x0 hchgLo hcr0x0 hdl hep0 hg1c3x0 hg1c3x2 hloss hmcap hpe0x0 hpeq hsc1x1 hsf hwr hzd
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step1exterior37 badI hDeq hH haway0x0 hcf hchgLo hcr0x0 hdl hep0 hg1c3x0 hg1c3x2 hloss hmcap hmp hpb0x1 hpeq hsc1x1 hsf hwr hzd
            · exact step1exterior38 badI hDeq hH haway0x0 hcf hchgLo hcr0x0 hdl hep0 hg1c3x0 hg1c3x2 hh hloss hmcap hmp hpb1x1 hpeq hsc1x1 hsf hwr hzd
            · exact step1exterior39 badI hDeq hH haway0x0 hcf hchgLo hcr0x0 hdl hep0 hg1c3x0 hg1c3x2 hh hloss hmcap hmp hpb2x1 hpeq hsc1x1 hsf hwr hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1exterior40 badI hDeq hH haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c3x0 hg1c3x1 hg1c3x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step1exterior41 badI hDeq hH haway0x0 hcf hchgLo hcr1x0 hdl hep0 hg hg1c3x0 hg1c3x2 hm hmp ho hpb0x1 hsf hyd
            · exact step1exterior42 badI hDeq hH haway0x0 hcf hchgLo hcr1x0 hdl hep0 hff hg1c3x0 hg1c3x2 hh hmcap hmp ho hpb1x1 hpe1x0 hsf hwr hyd hyy1
            · exact step1exterior43 badI hDeq hH haway0x0 hcf hchgLo hcr1x0 hdl hep0 hff hg1c3x0 hg1c3x2 hh hmcap hmp ho hpb2x1 hpe1x0 hsf hwr hyd hyy1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1exterior44 badI hDeq hH haway0x0 hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c3x0 hg1c3x1 hg1c3x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · exact step1exterior45 badI hDeq hH haway0x0 hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c3x0 hg1c3x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1 hzd
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩ | ⟨hg1c3x0,hg1c3x1,hg1c3x2⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step1exterior46 badI hDeq hH hSeq hVeq haway1x0 hchg hdeq hg1c0x0 hg1c0x1 hlo hloss ho hpeq hratio hsc0x1 hsf hwp
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1exterior47 badI hDeq hH hSeq hVeq haway1x0 hchg hdeq hep0 hff hg1c0x0 hg1c0x1 hh hlo hm ho hpe0x1 hratio hsf hwp hyy1
          · exact step1exterior48 badI hDeq hH hSeq hVeq haway1x0 hchg hcr0x0 hdeq hdl hep0 hff hg1c0x0 hg1c0x1 hh hlo hmcap hpe1x0 hratio hsf hwp hwr hyy1 hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1exterior47 badI hDeq hH hSeq hVeq haway1x0 hchg hdeq hep0 hff hg1c0x0 hg1c0x1 hh hlo hm ho hpe0x1 hratio hsf hwp hyy1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step1exterior49 badI hDeq hH hSeq hVeq haway1x0 hcf hchg hdeq hg hg1c0x0 hg1c0x1 hlo hmp ho hpb0x1 hratio hsf hwp
            · exact step1exterior50 badI hDeq hH hSeq hVeq haway1x0 hcf hchg hdeq hep0 hff hg1c0x0 hg1c0x1 hh hlo hmcap hmp ho hpb1x1 hpe1x0 hratio hsf hwp hwr hyy1
            · exact step1exterior51 badI hDeq hH hSeq hVeq haway1x0 hcf hchg hdeq hep0 hg1c0x0 hg1c0x1 hh hlo hm hmp ho hpb2x1 hratio hsf hwp hwr
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1exterior47 badI hDeq hH hSeq hVeq haway1x0 hchg hdeq hep0 hff hg1c0x0 hg1c0x1 hh hlo hm ho hpe0x1 hratio hsf hwp hyy1
          · exact step1exterior52 badI hDeq hH hSeq hVeq haway1x0 hchg hcr2x1 hdeq hdl hep0 hff hg1c0x0 hg1c0x1 hh hlo hmcap hpe1x0 hratio hsf hwp hwr hyy1 hzd
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step1exterior53 badI hDeq hH hP hSeq hVeq haway1x0 hcf hchg hdeq hg1c1x0 hg1c1x1 hlo hloss ho hpeq hratio hsc0x1 hsf
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1exterior54 badI hDeq hH hSeq hVeq haway1x0 hchg hcr0x0 hdeq hep0 hg1c1x0 hg1c1x1 hlo hloss hmcap hpe0x0 hpeq hratio hsc1x1 hsf hwr hzd
          · exact step1exterior55 badI hDeq hH hSeq hVeq haway1x0 hchg hcr0x0 hdeq hdl hep0 hff hg hg1c1x0 hg1c1x1 hh hlo hmcap hpe1x0 hratio hsf hwr hyy1 hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1exterior56 badI hDeq hH hP hSeq hVeq haway1x0 hcf hchg hdeq hep0 hff hg1c1x0 hg1c1x1 hh hlo hloss ho hpe0x0 hpe0x1 hpeq hratio hsc1x1 hsf hyy1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step1exterior57 badI hDeq hP hSeq hVeq haway1x0 hcf hchg hdeq hdl hep0 hg hg1c1x0 hg1c1x1 hlo hm hmp ho hpb0x1 hratio hsf
            · exact step1exterior58 badI hDeq hP hSeq hVeq haway1x0 hcf hchg hdeq hdl hep0 hg1c1x0 hg1c1x1 hh hlo hm hmp ho hpb1x1 hratio hsf hwr
            · exact step1exterior59 badI hDeq hH hP hSeq hVeq haway1x0 hcf hchg hdeq hep0 hff hg hg1c1x0 hg1c1x1 hh hlo hmcap hmp hpb2x1 hpe1x0 hratio hsf hwr hyy1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1exterior56 badI hDeq hH hP hSeq hVeq haway1x0 hcf hchg hdeq hep0 hff hg1c1x0 hg1c1x1 hh hlo hloss ho hpe0x0 hpe0x1 hpeq hratio hsc1x1 hsf hyy1
          · exact step1exterior60 badI hDeq hH hSeq hVeq haway1x0 hchg hcr2x1 hdeq hdl hep0 hff hg hg1c1x0 hg1c1x1 hh hlo hmcap hpe1x0 hratio hsf hwr hyy1 hzd
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step1exterior61 badI hDeq hH hP hSeq hVeq haway1x0 hcf hchg hdeq hg1c2x0 hg1c2x2 hlo hloss ho hpeq hratio hsc0x1 hsf
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1exterior62 badI hDeq hH hSeq hVeq haway1x0 hchg hcr0x0 hdeq hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap hpe0x0 hpeq hratio hsc1x1 hsf hwr hzd
          · rcases heven with heven0x0 | heven1x0 | heven2x0
            · exact step1exterior63 badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq hdl hep0 heven0x0 hg1c2x0 hg1c2x2 hlo hloss hpe1x0 hpeq hratio hsc1x1 hsf hwr hzd
            · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
              · exact step1exterior64 badI hDeq hH hSeq hVeq hcf hchg hcr0x0 hdeq heven1x0 hg1c2x0 hg1c2x2 hlo hloss hmcap hmp hpb0x1 hpeq hratio hsc1x1 hsf hwr hzd
              · exact step1exterior65 badI hDeq hH hSeq hVeq hcf hchg hcr0x0 hdeq hep0 heven1x0 hg1c2x0 hg1c2x2 hh hlo hloss hmcap hmp hpb1x1 hpeq hratio hsc1x1 hsf hwr hzd
              · exact step1exterior66 badI hDeq hH hSeq hVeq hcf hchg hcr0x0 hdeq hep0 heven1x0 hg1c2x0 hg1c2x2 hh hlo hloss hmcap hmp hpb2x1 hpeq hratio hsc1x1 hsf hwr hzd
            · rcases hrg with hrg0x0 | hrg1x0
              · exact step1exterior67 badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq hdl hep0 heven2x0 hg1c2x0 hg1c2x2 hloss hpe1x0 hpeq hratio hrg0x0 hsc1x1 hsf hwr hzd
              · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
                · exact step1exterior68 badI hDeq hH hSeq hVeq hcf hchg hcr0x0 hdeq heven2x0 hg1c2x0 hg1c2x2 hloss hmcap hmp hpb0x1 hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
                · exact step1exterior69 badI hDeq hH hSeq hVeq hcf hchg hcr0x0 hdeq hep0 heven2x0 hg1c2x0 hg1c2x2 hh hloss hmp hpb1x0 hpb1x1 hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
                · exact step1exterior70 badI hDeq hSeq hVeq hcf hchg hcr0x0 hdeq hdl hep0 heven2x0 hg1c2x0 hg1c2x2 hh hloss hmp hpb2x0 hpb2x1 hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1exterior71 badI hDeq hH hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step1exterior72 badI hDeq hH hcf hchg hcr1x0 hcr1x1 hdl hep0 hg1c2x0 hg1c2x1 hg1c2x2 hlo hm hmp ho hpb0x1 hsf hyd
            · exact step1exterior73 badI hDeq hH hcf hchg hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hlo hmcap hmp ho hpb1x1 hpe1x0 hsf hwr hyd hyy1
            · exact step1exterior74 badI hDeq hH hcf hchg hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hlo hmcap hmp ho hpb2x1 hpe1x0 hsf hwr hyd hyy1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1exterior75 badI hDeq hH hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · exact step1exterior76 badI hDeq hH hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x2 hh hlo hmcap ho hpe1x0 hsf hwr hyd hyy1 hzd
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step1exterior77 badI hDeq hH hP hcf hchgLo hdl hep0 hg1c3x0 hg1c3x2 hlo hloss hm ho hpeq hsc0x1 hsf
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1exterior78 badI hDeq hH hchgLo hcr0x0 hdl hep0 hg1c3x0 hg1c3x2 hlo hloss hmcap hpe0x0 hpeq hsc1x1 hsf hwr hzd
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step1exterior79 badI hDeq hH hcf hchgLo hcr0x0 hdl hep0 hg1c3x0 hg1c3x2 hlo hloss hmcap hmp hpb0x1 hpeq hsc1x1 hsf hwr hzd
            · exact step1exterior80 badI hDeq hH hcf hchgLo hcr0x0 hdl hep0 hg1c3x0 hg1c3x2 hh hlo hloss hmcap hmp hpb1x1 hpeq hsc1x1 hsf hwr hzd
            · exact step1exterior81 badI hDeq hH hcf hchgLo hcr0x0 hdl hep0 hg1c3x0 hg1c3x2 hh hlo hloss hmp hpb2x0 hpb2x1 hpeq hsc1x1 hsf hwr hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1exterior82 badI hDeq hH hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c3x0 hg1c3x1 hg1c3x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step1exterior83 badI hDeq hH hcf hchgLo hcr1x0 hdl hep0 hg hg1c3x0 hg1c3x2 hlo hm hmp ho hpb0x1 hsf hyd
            · exact step1exterior84 badI hDeq hH hcf hchgLo hcr1x0 hdl hep0 hff hg1c3x0 hg1c3x2 hh hlo hmcap hmp ho hpb1x1 hpe1x0 hsf hwr hyd hyy1
            · exact step1exterior85 badI hDeq hH hcf hchgLo hcr1x0 hdl hep0 hff hg1c3x0 hg1c3x2 hh hlo hmcap hmp ho hpb2x1 hpe1x0 hsf hwr hyd hyy1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1exterior86 badI hDeq hH hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c3x0 hg1c3x1 hg1c3x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · exact step1exterior87 badI hDeq hH hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c3x0 hg1c3x2 hh hlo hmcap ho hpe1x0 hsf hwr hyd hyy1 hzd
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩ | ⟨hg1c3x0,hg1c3x1,hg1c3x2⟩
    · exact step1exterior88 badI hDeq hH hSeq hVeq haway2x0 hchg hdeq hdl hep0 hg1c0x0 hg1c0x1 hlo hm ho hratio hsf hwp
    · exact step1exterior89 badI hDeq hH hP hSeq hVeq haway2x0 hcf hchg hdeq hdl hep0 hg1c1x0 hg1c1x1 hlo hm ho hratio hsf
    · exact step1exterior90 badI hDeq hH hP hSeq hVeq haway2x0 hcf hchg hdeq hdl hep0 hg1c2x0 hg1c2x2 hlo hm ho hratio hsf
    · exact step1exterior91 badI hDeq hH hP hSeq hVeq haway2x0 hcf hchgLo hdeq hdl hep0 hg1c3x0 hg1c3x2 hlo hm ho hratio hsf


private theorem step1high0 {o g1 P wp m zz e2 k loss R fw x ep chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hdl, hep0, hg1c0x0, hg1c0x1, hloss, hm, ho, hpeq, hsc0x1, hsf]

private theorem step1high1 {a o g1 wp m zz e2 k R x ep chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (ha : a = 0) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, ha, haway0x0, hchg, hdl, hep0, hg1c0x0, hg1c0x1, hm, ho, hpe0x1, hsf, hwp]

private theorem step1high2 {o g g1 P wp m zz e2 k R x ep pb chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hm : 0 ≤ m) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb0x1 : pb = 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hdl, hep0, hg, hg1c0x0, hg1c0x1, hm, hmp, ho, hpb0x1, hsf]

private theorem step1high3 {a h o g g1 P wp m zz e2 th k R x ep pb chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (ha : a = 0) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hP, ha, haway0x0, hcf, hchg, hdl, hep0, hg, hg1c0x0, hg1c0x1, hh, hmp, ho, hpb1x1, hpe1x0, hsf, hwr]

private theorem step1high4 {a h o g g1 P wp m zz e2 th k R x ep pb chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (ha : a = 0) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb2x0 : 0 ≤ th - ep - h) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) : False := by
  omega

private theorem step1high5 {g1 H : ℤ} (hH : 16 ≤ H) (hg1c1x0 : g1 = H) (hnear0x0 : g1 = 0) : False := by
  linarith only [hH, hg1c1x0, hnear0x0]

private theorem step1high6 {a o g g1 zd wp zz e2 k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg : 0 ≤ g) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hres : 0 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hVeq, ha, haway0x0, hchg, hcr0x0, hdeq, hg, hg1c1x0, hg1c1x2, hloss, hnear1x0, ho, hpeq, hres, hsc0x1, hsf, hzd]

private theorem step1high7 {o g1 yd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hm, hnear2x0, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step1high8 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 0) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear3x0 : H ≤ lg) (hpeq : fw = wp + (R - g1)) (hres : 0 ≤ a + zz + 4 * sc) (hsc0x0 : 2 * m ≤ th) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1high9 {o g1 yd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr1x0, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hm, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step1high10 {o g g1 yd zd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr2x0, hcr2x1, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hm, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step1high11 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hres : 0 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hVeq, ha, haway0x0, hchg, hcr0x0, hdeq, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hnear1x0, hpe0x0, hpeq, hres, hsc1x1, hsf, hwr, hzd]

private theorem step1high12 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr0x0, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hnear2x0, ho, hpe0x0, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step1high13 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hnear3x0 : H ≤ lg) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x0 : th ≤ 2 * m) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1high14 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg0x0 : 16 * az ≤ 5 * H) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1high15 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1high16 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1high17 {o g g1 yd zd P wp m zz e2 k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hm : 0 ≤ m) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb0x1 : pb = 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchg, hcr1x0, hcr1x1, hdl, hep0, hg1c1x0, hg1c1x1, hg1c1x2, hm, hmp, ho, hpb0x1, hsf, hyd]

private theorem step1high18 {h o g g1 yd zd P wp m zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchg, hcr1x0, hcr1x1, hdl, hep0, hg1c1x0, hg1c1x1, hg1c1x2, hh, hmp, ho, hpb1x1, hsc1x0, hsf, hwr, hyd]

private theorem step1high19 {h o g g1 yd zd P wp m zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchg, hcr1x0, hcr1x1, hdl, hep0, hg1c1x0, hg1c1x1, hg1c1x2, hh, hmp, ho, hpb2x1, hsc1x0, hsf, hwr, hyd]

private theorem step1high20 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1high21 {a o g g1 yd zd wp m zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 0) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, haway0x0, hchg, hcr2x0, hcr2x1, hdl, hep0, hg1c1x0, hg1c1x2, hmcap, ho, hpe1x0, hsf, hwr, hyd, hzd]

private theorem step1high22 {o g1 P wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hH, hP, haway0x0, hcf, hchgLo, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hm, ho, hpeq, hsc0x1, hsf]

private theorem step1high23 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1high24 {a o g g1 zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 0) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1high25 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1high26 {o g g1 yd P wp m zz e2 k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg : 0 ≤ g) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hm : 0 ≤ m) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb0x1 : pb = 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchgLo, hcr1x0, hdl, hep0, hg, hg1c2x0, hg1c2x2, hm, hmp, ho, hpb0x1, hsf, hyd]

private theorem step1high27 {h o g g1 yd zd P wp m zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hg1c2x0, hg1c2x1, hg1c2x2, hh, hmp, ho, hpb1x1, hsc1x0, hsf, hwr, hyd]

private theorem step1high28 {h o g g1 yd zd P wp m zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hg1c2x0, hg1c2x1, hg1c2x2, hh, hmp, ho, hpb2x1, hsc1x0, hsf, hwr, hyd]

private theorem step1high29 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1high30 {a o g g1 yd zd wp m zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 0) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, haway0x0, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hg1c2x0, hg1c2x2, hmcap, ho, hpe1x0, hsf, hwr, hyd, hzd]

private theorem step1high31 {a o g1 zd wp zz e2 k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hH, hVeq, ha, haway1x0, hchg, hdeq, hg1c0x0, hg1c0x1, hlo, hloss, ho, hpeq, hratio, hres, hsc0x1, hsf, hwp]

private theorem step1high32 {a o g1 zd wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hH, hVeq, ha, haway1x0, hchg, hdeq, hep0, hg1c0x0, hg1c0x1, hlo, hm, ho, hpe0x1, hratio, hres, hsf, hwp]

private theorem step1high33 {a o g g1 zd P wp zz e2 k kr R x Vv sc pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hlo : -H ≤ 4 * lg) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb0x1 : pb = 0) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hH, hVeq, ha, haway1x0, hcf, hchg, hdeq, hg, hg1c0x0, hg1c0x1, hlo, hmp, ho, hpb0x1, hratio, hres, hsf, hwp]

private theorem step1high34 {a h o g g1 zd P wp m zz e2 th k kr R x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hH, hVeq, ha, haway1x0, hcf, hchg, hdeq, hep0, hg1c0x0, hg1c0x1, hh, hlo, hmcap, hmp, ho, hpb1x1, hpe1x0, hratio, hres, hsf, hwp, hwr]

private theorem step1high35 {a h o g g1 zd P wp m zz e2 th k kr R x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hH, hVeq, ha, haway1x0, hcf, hchg, hdeq, hep0, hg1c0x0, hg1c0x1, hh, hlo, hm, hmp, ho, hpb2x1, hratio, hres, hsf, hwp, hwr]

private theorem step1high36 {a o g1 zd P wp zz e2 k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hH, hP, hVeq, ha, haway1x0, hcf, hchg, hdeq, hg1c1x0, hg1c1x2, hlo, hloss, ho, hpeq, hratio, hres, hsc0x1, hsf]

private theorem step1high37 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, hVeq, ha, haway1x0, hcf, hchg, hcr0x0, hdeq, hep0, hg1c1x0, hg1c1x2, hlo, hloss, ho, hpe0x0, hpeq, hratio, hres, hsc1x1, hsf, hwr, hzd]

private theorem step1high38 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg0x0 : 16 * az ≤ 5 * H) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1high39 {H az : ℤ} (hH : 16 ≤ H) (heven0x0 : 16 * az ≤ 5 * H) (hrg1x0 : 6 * H ≤ 16 * az) : False := by
  linarith only [hH, heven0x0, hrg1x0]

private theorem step1high40 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (heven1x0 : 7 * H ≤ 16 * az) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hchg, hcr0x0, hdeq, heven1x0, hg1c1x0, hg1c1x2, hlo, hloss, hmcap, hpe1x0, hpeq, hratio, hsc1x1, hsf, hwr, hzd]

private theorem step1high41 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (heven2x0 : 0 ≤ lg) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1high42 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1high43 {o g g1 yd zd P wp m zz e2 k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb0x1 : pb = 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hcf, hchg, hcr1x0, hcr1x1, hdl, hep0, hg1c1x0, hg1c1x1, hg1c1x2, hlo, hm, hmp, ho, hpb0x1, hsf, hyd]

private theorem step1high44 {h o g g1 yd zd P wp m zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hcf, hchg, hcr1x0, hcr1x1, hdl, hep0, hg1c1x0, hg1c1x1, hg1c1x2, hh, hlo, hmp, ho, hpb1x1, hsc1x0, hsf, hwr, hyd]

private theorem step1high45 {h o g g1 yd zd P wp m zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hcf, hchg, hcr1x0, hcr1x1, hdl, hep0, hg1c1x0, hg1c1x1, hg1c1x2, hh, hlo, hmp, ho, hpb2x1, hsc1x0, hsf, hwr, hyd]

private theorem step1high46 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1high47 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hlo, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1, hzd]

private theorem step1high48 {o g1 P wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hH, hP, hcf, hchgLo, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hm, ho, hpeq, hsc0x1, hsf]

private theorem step1high49 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1high50 {a o g g1 zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 0) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1high51 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1high52 {o g g1 yd P wp m zz e2 k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg : 0 ≤ g) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb0x1 : pb = 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hcf, hchgLo, hcr1x0, hdl, hep0, hg, hg1c2x0, hg1c2x2, hlo, hm, hmp, ho, hpb0x1, hsf, hyd]

private theorem step1high53 {h o g g1 yd zd P wp m zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hcf, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, hmp, ho, hpb1x1, hsc1x0, hsf, hwr, hyd]

private theorem step1high54 {h o g g1 yd zd P wp m zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hcf, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, hmp, ho, hpb2x1, hsc1x0, hsf, hwr, hyd]

private theorem step1high55 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1high56 {a o g g1 yd zd wp m zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 0) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hmcap, ho, hpe1x0, hsf, hwr, hyd, hzd]

private theorem step1high57 {o g1 zd wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (ho : 0 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway2x0, hchg, hdeq, hdl, hep0, hg1c0x0, hg1c0x1, hlo, hm, ho, hratio, hsf, hwp]

private theorem step1high58 {o g1 zd P wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (ho : 0 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hH, hP, hSeq, hVeq, haway2x0, hcf, hchg, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hlo, hm, ho, hratio, hsf]

private theorem step1high59 {o g1 zd P wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (ho : 0 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hH, hP, hSeq, hVeq, haway2x0, hcf, hchgLo, hdeq, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hm, ho, hratio, hsf]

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
    (hres : 0 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az)
    (lg : ℤ) (hlo : -H ≤ 4 * lg)
    (heven : 16 * az ≤ 5 * H ∨ 7 * H ≤ 16 * az ∨ 0 ≤ lg)
    (haway : 0 ≤ lg ∨ H ≤ 4 * (4 * az - zd) ∨ 4 * (4 * az - zd) ≤ -H)
    (hnear : g1 = 0 ∨ 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H ∨ 4 * (g1 + yd - wp) ≤ 3 * H ∨ H ≤ lg) :
    10000 * (g1 - R) ≤ 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) := by
  by_contra! bad
  have badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; omega
  rcases haway with haway0x0 | haway1x0 | haway2x0
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step1high0 badI hDeq hP haway0x0 hcf hchg hdl hep0 hg1c0x0 hg1c0x1 hloss hm ho hpeq hsc0x1 hsf
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1high1 badI hDeq ha haway0x0 hchg hdl hep0 hg1c0x0 hg1c0x1 hm ho hpe0x1 hsf hwp
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step1high2 badI hDeq hP haway0x0 hcf hchg hdl hep0 hg hg1c0x0 hg1c0x1 hm hmp ho hpb0x1 hsf
          · exact step1high3 badI hDeq hP ha haway0x0 hcf hchg hdl hep0 hg hg1c0x0 hg1c0x1 hh hmp ho hpb1x1 hpe1x0 hsf hwr
          · exact step1high4 badI hDeq ha haway0x0 hcf hchg hdl hep0 hg1c0x0 hg1c0x1 hh hmp ho hpb2x0 hpb2x1 hpe1x0 hsf hwp hwr
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
          · exact step1high5 hH hg1c1x0 hnear0x0
          · exact step1high6 badI hDeq hH hVeq ha haway0x0 hchg hcr0x0 hdeq hg hg1c1x0 hg1c1x2 hloss hnear1x0 ho hpeq hres hsc0x1 hsf hzd
          · exact step1high7 badI hDeq hH haway0x0 hchg hdl hep0 hg1c1x0 hg1c1x2 hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
          · exact step1high8 badI hDeq hSeq ha hchg hcr0x0 hg1c1x0 hg1c1x2 hloss hm hnear3x0 hpeq hres hsc0x0 hsc0x1 hsf hwr hzd
        · exact step1high9 badI hDeq hH haway0x0 hchg hcr1x0 hdl hep0 hg1c1x0 hg1c1x2 hloss hm ho hpeq hsc0x1 hsf hyd
        · exact step1high10 badI hDeq hH haway0x0 hchg hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hloss hm ho hpeq hsc0x1 hsf hyd
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
            · exact step1high5 hH hg1c1x0 hnear0x0
            · exact step1high11 badI hDeq hH hVeq ha haway0x0 hchg hcr0x0 hdeq hep0 hg1c1x0 hg1c1x2 hloss hmcap hnear1x0 hpe0x0 hpeq hres hsc1x1 hsf hwr hzd
            · exact step1high12 badI hDeq hH haway0x0 hchg hcr0x0 hdl hep0 hg1c1x0 hg1c1x2 hloss hnear2x0 ho hpe0x0 hpeq hsc1x1 hsf hwr hyd hzd
            · exact step1high13 badI hDeq hchg hcr0x0 hdl hep0 hg1c1x0 hg1c1x2 hloss hnear3x0 hpe0x0 hpeq hsc1x0 hsc1x1 hsf hwr hzd
          · rcases hrg with hrg0x0 | hrg1x0
            · exact step1high14 badI hDeq hH hSeq hVeq ha haway0x0 hchg hcr0x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hloss hpe1x0 hpeq hratio hrg0x0 hsc1x1 hsf hwr hzd
            · exact step1high15 badI hDeq hH hSeq hVeq ha haway0x0 hchg hcr0x0 hdeq hg1c1x0 hg1c1x2 hloss hmcap hpe1x0 hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1high16 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step1high17 badI hDeq hH haway0x0 hcf hchg hcr1x0 hcr1x1 hdl hep0 hg1c1x0 hg1c1x1 hg1c1x2 hm hmp ho hpb0x1 hsf hyd
            · exact step1high18 badI hDeq hH haway0x0 hcf hchg hcr1x0 hcr1x1 hdl hep0 hg1c1x0 hg1c1x1 hg1c1x2 hh hmp ho hpb1x1 hsc1x0 hsf hwr hyd
            · exact step1high19 badI hDeq hH haway0x0 hcf hchg hcr1x0 hcr1x1 hdl hep0 hg1c1x0 hg1c1x1 hg1c1x2 hh hmp ho hpb2x1 hsc1x0 hsf hwr hyd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1high20 badI hDeq hH haway0x0 hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · exact step1high21 badI hDeq hH ha haway0x0 hchg hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hmcap ho hpe1x0 hsf hwr hyd hzd
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step1high22 badI hDeq hH hP haway0x0 hcf hchgLo hdl hep0 hg1c2x0 hg1c2x2 hloss hm ho hpeq hsc0x1 hsf
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1high23 badI hDeq hH haway0x0 hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hpe0x0 hpeq hsc1x1 hsf hwr hzd
          · exact step1high24 badI hDeq hH ha haway0x0 hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hpe1x0 hpeq hsc1x1 hsf hwr hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1high25 badI hDeq hH haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step1high26 badI hDeq hH haway0x0 hcf hchgLo hcr1x0 hdl hep0 hg hg1c2x0 hg1c2x2 hm hmp ho hpb0x1 hsf hyd
            · exact step1high27 badI hDeq hH haway0x0 hcf hchgLo hcr1x0 hcr1x1 hdl hep0 hg1c2x0 hg1c2x1 hg1c2x2 hh hmp ho hpb1x1 hsc1x0 hsf hwr hyd
            · exact step1high28 badI hDeq hH haway0x0 hcf hchgLo hcr1x0 hcr1x1 hdl hep0 hg1c2x0 hg1c2x1 hg1c2x2 hh hmp ho hpb2x1 hsc1x0 hsf hwr hyd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1high29 badI hDeq hH haway0x0 hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · exact step1high30 badI hDeq hH ha haway0x0 hchgLo hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hmcap ho hpe1x0 hsf hwr hyd hzd
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step1high31 badI hDeq hH hVeq ha haway1x0 hchg hdeq hg1c0x0 hg1c0x1 hlo hloss ho hpeq hratio hres hsc0x1 hsf hwp
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1high32 badI hDeq hH hVeq ha haway1x0 hchg hdeq hep0 hg1c0x0 hg1c0x1 hlo hm ho hpe0x1 hratio hres hsf hwp
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step1high33 badI hDeq hH hVeq ha haway1x0 hcf hchg hdeq hg hg1c0x0 hg1c0x1 hlo hmp ho hpb0x1 hratio hres hsf hwp
          · exact step1high34 badI hDeq hH hVeq ha haway1x0 hcf hchg hdeq hep0 hg1c0x0 hg1c0x1 hh hlo hmcap hmp ho hpb1x1 hpe1x0 hratio hres hsf hwp hwr
          · exact step1high35 badI hDeq hH hVeq ha haway1x0 hcf hchg hdeq hep0 hg1c0x0 hg1c0x1 hh hlo hm hmp ho hpb2x1 hratio hres hsf hwp hwr
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step1high36 badI hDeq hH hP hVeq ha haway1x0 hcf hchg hdeq hg1c1x0 hg1c1x2 hlo hloss ho hpeq hratio hres hsc0x1 hsf
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1high37 badI hDeq hH hP hVeq ha haway1x0 hcf hchg hcr0x0 hdeq hep0 hg1c1x0 hg1c1x2 hlo hloss ho hpe0x0 hpeq hratio hres hsc1x1 hsf hwr hzd
          · rcases hrg with hrg0x0 | hrg1x0
            · exact step1high38 badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hlo hloss hpe1x0 hpeq hratio hrg0x0 hsc1x1 hsf hwr hzd
            · rcases heven with heven0x0 | heven1x0 | heven2x0
              · exact step1high39 hH heven0x0 hrg1x0
              · exact step1high40 badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq heven1x0 hg1c1x0 hg1c1x2 hlo hloss hmcap hpe1x0 hpeq hratio hsc1x1 hsf hwr hzd
              · exact step1high41 badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq heven2x0 hg1c1x0 hg1c1x2 hloss hmcap hpe1x0 hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1high42 badI hDeq hH hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step1high43 badI hDeq hH hcf hchg hcr1x0 hcr1x1 hdl hep0 hg1c1x0 hg1c1x1 hg1c1x2 hlo hm hmp ho hpb0x1 hsf hyd
            · exact step1high44 badI hDeq hH hcf hchg hcr1x0 hcr1x1 hdl hep0 hg1c1x0 hg1c1x1 hg1c1x2 hh hlo hmp ho hpb1x1 hsc1x0 hsf hwr hyd
            · exact step1high45 badI hDeq hH hcf hchg hcr1x0 hcr1x1 hdl hep0 hg1c1x0 hg1c1x1 hg1c1x2 hh hlo hmp ho hpb2x1 hsc1x0 hsf hwr hyd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1high46 badI hDeq hH hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · exact step1high47 badI hDeq hH hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x2 hh hlo hmcap ho hpe1x0 hsf hwr hyd hyy1 hzd
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step1high48 badI hDeq hH hP hcf hchgLo hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hm ho hpeq hsc0x1 hsf
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1high49 badI hDeq hH hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap hpe0x0 hpeq hsc1x1 hsf hwr hzd
          · exact step1high50 badI hDeq hH ha hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap hpe1x0 hpeq hsc1x1 hsf hwr hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1high51 badI hDeq hH hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step1high52 badI hDeq hH hcf hchgLo hcr1x0 hdl hep0 hg hg1c2x0 hg1c2x2 hlo hm hmp ho hpb0x1 hsf hyd
            · exact step1high53 badI hDeq hH hcf hchgLo hcr1x0 hcr1x1 hdl hep0 hg1c2x0 hg1c2x1 hg1c2x2 hh hlo hmp ho hpb1x1 hsc1x0 hsf hwr hyd
            · exact step1high54 badI hDeq hH hcf hchgLo hcr1x0 hcr1x1 hdl hep0 hg1c2x0 hg1c2x1 hg1c2x2 hh hlo hmp ho hpb2x1 hsc1x0 hsf hwr hyd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1high55 badI hDeq hH hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · exact step1high56 badI hDeq hH ha hchgLo hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hlo hmcap ho hpe1x0 hsf hwr hyd hzd
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · exact step1high57 badI hDeq hH hSeq hVeq haway2x0 hchg hdeq hdl hep0 hg1c0x0 hg1c0x1 hlo hm ho hratio hsf hwp
    · exact step1high58 badI hDeq hH hP hSeq hVeq haway2x0 hcf hchg hdeq hdl hep0 hg1c1x0 hg1c1x2 hlo hm ho hratio hsf
    · exact step1high59 badI hDeq hH hP hSeq hVeq haway2x0 hcf hchgLo hdeq hdl hep0 hg1c2x0 hg1c2x2 hlo hm ho hratio hsf


private theorem step1exception0 {o g1 P wp m zz e2 k loss R fw x ep chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hdl, hep0, hg1c0x0, hg1c0x1, hloss, hm, ho, hpeq, hsc0x1, hsf]

private theorem step1exception1 {a h o g g1 P wp m yy zz e2 th k loss R fw x ep chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step1exception2 {o g g1 P wp m zz e2 k R x ep pb chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hm : 0 ≤ m) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb0x1 : pb = 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hdl, hep0, hg, hg1c0x0, hg1c0x1, hm, hmp, ho, hpb0x1, hsf]

private theorem step1exception3 {h o g g1 P wp m zz e2 th k R x ep pb chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hm : 0 ≤ m) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hdl, hep0, hg1c0x0, hg1c0x1, hh, hm, hmp, ho, hpb1x1, hsf, hwr]

private theorem step1exception4 {a h o g g1 P wp m yy zz e2 th k R x ep pb chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hmp : g - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  rcases (show th ≤ (1) ∨ (2) ≤ th by omega) with split2|split2
  · rcases (show pb ≤ (0) ∨ (1) ≤ pb by omega) with split1|split1
    · linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hdl, hep0, hff, hg1c0x0, hg1c0x1, hh, hmp, hpb2x0, hpb2x1, hpe1x0, hsf, hwp, hwr, hyy1, split2, split1]
    · linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hdl, hep0, hff, hg1c0x0, hg1c0x1, hh, hmp, hpb2x0, hpb2x1, hpe1x0, hsf, hwp, hwr, hyy1, split2, split1]
  · linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hdl, hep0, hff, hg1c0x0, hg1c0x1, hh, hmp, hpb2x0, hpb2x1, hpe1x0, hsf, hwp, hwr, hyy1, split2]

private theorem step1exception5 {g1 H : ℤ} (hH : 16 ≤ H) (hg1c1x0 : g1 = H) (hnear0x0 : g1 = 0) : False := by
  linarith only [hH, hg1c1x0, hnear0x0]

private theorem step1exception6 {a o g1 zd P wp zz e2 k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hres : 0 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, hVeq, ha, haway0x0, hcf, hchg, hdeq, hg1c1x0, hg1c1x2, hloss, hnear1x0, ho, hpeq, hres, hsc0x1, hsf, hzd]

private theorem step1exception7 {o g1 yd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hm, hnear2x0, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step1exception8 {o g1 P wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear3x0 : H ≤ lg) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  omega

private theorem step1exception9 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hres : 0 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hVeq, ha, haway0x0, hchg, hcr0x0, hdeq, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hnear1x0, hpe0x0, hpeq, hres, hsc1x1, hsf, hwr, hzd]

private theorem step1exception10 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr0x0, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hnear2x0, ho, hpe0x0, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step1exception11 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hnear3x0 : H ≤ lg) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x0 : th ≤ 2 * m) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1exception12 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg0x0 : 16 * az ≤ 5 * H) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway0x0, hchg, hcr0x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hpe1x0, hpeq, hratio, hrg0x0, hsc1x1, hsf, hwr, hzd]

private theorem step1exception13 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, ha, haway0x0, hcf, hchg, hcr0x0, hdeq, hg1c1x0, hg1c1x1, hg1c1x2, hloss, hmp, hpb0x1, hpe1x0, hpeq, hratio, hres, hrg1x0, hsc1x1, hsf, hwr]

private theorem step1exception14 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway0x0, hcf, hchg, hcr0x0, hdeq, hep0, hg1c1x0, hg1c1x1, hg1c1x2, hh, hloss, hmp, hpb1x1, hpe1x0, hpeq, hratio, hrg1x0, hsc1x1, hsf, hwr]

private theorem step1exception15 {h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1exception16 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1exception17 {o g g1 yd zd P wp m zz e2 k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hm : 0 ≤ m) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb0x1 : pb = 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchg, hcr1x0, hcr1x1, hdl, hep0, hg1c1x0, hg1c1x1, hg1c1x2, hm, hmp, ho, hpb0x1, hsf, hyd]

private theorem step1exception18 {a h o g g1 yd P wp m yy zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hmcap, hmp, ho, hpb1x1, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1exception19 {a h o g g1 yd P wp m yy zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hmcap, hmp, ho, hpb2x1, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1exception20 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1exception21 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1, hzd]

private theorem step1exception22 {o g1 P wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hH, hP, haway0x0, hcf, hchgLo, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hm, ho, hpeq, hsc0x1, hsf]

private theorem step1exception23 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1exception24 {a o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 1 ≤ a) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hH, ha, haway0x0, hcf, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x1, hg1c2x2, hloss, hmp, hpb0x1, hpe1x0, hpeq, hsc1x1, hsf, hwr]

private theorem step1exception25 {a h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 1 ≤ a) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, haway0x0, hcf, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hh, hloss, hmp, hpb1x1, hpe1x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1exception26 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1exception27 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1exception28 {o g g1 yd P wp m zz e2 k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg : 0 ≤ g) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hm : 0 ≤ m) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb0x1 : pb = 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchgLo, hcr1x0, hdl, hep0, hg, hg1c2x0, hg1c2x2, hm, hmp, ho, hpb0x1, hsf, hyd]

private theorem step1exception29 {a h o g g1 yd P wp m yy zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchgLo, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hmcap, hmp, ho, hpb1x1, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1exception30 {a h o g g1 yd P wp m yy zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchgLo, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hmcap, hmp, ho, hpb2x1, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1exception31 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1exception32 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1, hzd]

private theorem step1exception33 {a h o g1 zd wp yy zz e2 k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hVeq, ha, haway1x0, hchg, hdeq, hff, hg1c0x0, hg1c0x1, hh, hlo, hloss, hpeq, hratio, hres, hsc0x1, hsf, hwp, hyy1]

private theorem step1exception34 {a h o g1 zd wp m yy zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hpe0x0 : ep ≤ th - m) (hpe0x1 : ep ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hVeq, ha, haway1x0, hchg, hdeq, hep0, hff, hg1c0x0, hg1c0x1, hh, hlo, hloss, hpe0x0, hpe0x1, hpeq, hratio, hres, hsc1x1, hsf, hwp, hyy1]

private theorem step1exception35 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hVeq, ha, haway1x0, hcf, hchg, hdeq, hdl, hep0, hg1c0x0, hg1c0x1, hlo, hloss, hmcap, hmp, hpb0x1, hpe1x0, hpeq, hratio, hres, hsc1x1, hsf, hwr]

private theorem step1exception36 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hP, hVeq, ha, haway1x0, hcf, hchg, hdeq, hdl, hep0, hg1c0x0, hg1c0x1, hh, hlo, hloss, hmp, ho, hpb1x1, hpe1x0, hpeq, hratio, hres, hsc1x1, hsf, hwr]

private theorem step1exception37 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hH, hP, hVeq, ha, haway1x0, hcf, hchg, hdeq, hep0, hg1c0x0, hg1c0x1, hh, hlo, hloss, hmp, ho, hpb2x1, hpe1x0, hpeq, hratio, hres, hsc1x1, hsf, hwr]

private theorem step1exception38 {a h o g1 zd P wp yy zz e2 k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hP, hVeq, ha, haway1x0, hcf, hchg, hdeq, hff, hg1c1x0, hg1c1x2, hh, hlo, hloss, hpeq, hratio, hres, hsc0x1, hsf, hyy1]

private theorem step1exception39 {a h o g g1 zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, hVeq, haway1x0, hcf, hchg, hcr0x0, hdeq, hep0, hff, hg1c1x0, hg1c1x2, hh, hlo, hloss, ho, hpe0x0, hpeq, hratio, hres, hsc1x1, hsf, hwr, hyy1, hzd]

private theorem step1exception40 {a h o g1 yd wp m yy zz e2 k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hlo, hm, ho, hpe0x1, hsf, hyd, hyy1]

private theorem step1exception41 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1exception42 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (heven0x0 : 16 * az ≤ 5 * H) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  rcases (show Vv ≤ (-1) ∨ (0) ≤ Vv by omega) with split1|split1
  · linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hchg, hcr0x0, hdeq, hdl, hep0, heven0x0, hg1c1x0, hg1c1x2, hlo, hloss, hpe1x0, hpeq, hratio, hsc1x1, hsf, hwr, hzd, split1]
  · linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hchg, hcr0x0, hdeq, hdl, hep0, heven0x0, hg1c1x0, hg1c1x2, hlo, hloss, hpe1x0, hpeq, hratio, hsc1x1, hsf, hwr, hzd, split1]

private theorem step1exception43 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (heven1x0 : 7 * H ≤ 16 * az) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, ha, hcf, hchg, hcr0x0, hdeq, heven1x0, hg1c1x0, hg1c1x1, hg1c1x2, hlo, hloss, hmp, hpb0x1, hpe1x0, hpeq, hratio, hres, hsc1x1, hsf, hwr]

private theorem step1exception44 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (heven1x0 : 7 * H ≤ 16 * az) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, ha, hcf, hchg, hcr0x0, hdeq, hep0, heven1x0, hg1c1x0, hg1c1x1, hg1c1x2, hh, hlo, hloss, hmp, hpb1x1, hpe1x0, hpeq, hratio, hres, hsc1x1, hsf, hwr]

private theorem step1exception45 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (heven1x0 : 7 * H ≤ 16 * az) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hcr0x0, hdeq, hep0, heven1x0, hg1c1x0, hg1c1x1, hg1c1x2, hh, hlo, hloss, hmp, hpb2x1, hpe1x0, hpeq, hratio, hsc1x1, hsf, hwr]

private theorem step1exception46 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (heven2x0 : 0 ≤ lg) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg0x0 : 16 * az ≤ 5 * H) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hchg, hcr0x0, hdeq, hdl, hep0, heven2x0, hg1c1x0, hg1c1x2, hloss, hpe1x0, hpeq, hratio, hrg0x0, hsc1x1, hsf, hwr, hzd]

private theorem step1exception47 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (heven2x0 : 0 ≤ lg) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, ha, hcf, hchg, hcr0x0, hdeq, heven2x0, hg1c1x0, hg1c1x1, hg1c1x2, hloss, hmp, hpb0x1, hpe1x0, hpeq, hratio, hres, hrg1x0, hsc1x1, hsf, hwr]

private theorem step1exception48 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (heven2x0 : 0 ≤ lg) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hcr0x0, hdeq, hep0, heven2x0, hg1c1x0, hg1c1x1, hg1c1x2, hh, hloss, hmp, hpb1x1, hpe1x0, hpeq, hratio, hrg1x0, hsc1x1, hsf, hwr]

private theorem step1exception49 {h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (heven2x0 : 0 ≤ lg) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1exception50 {o g g1 yd zd P wp m zz e2 k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb0x1 : pb = 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hcf, hchg, hcr1x0, hcr1x1, hdl, hep0, hg1c1x0, hg1c1x1, hg1c1x2, hlo, hm, hmp, ho, hpb0x1, hsf, hyd]

private theorem step1exception51 {h o g g1 yd zd P wp m zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hcf, hchg, hcr1x0, hcr1x1, hdl, hep0, hg1c1x0, hg1c1x1, hg1c1x2, hh, hlo, hmp, ho, hpb1x1, hsc1x0, hsf, hwr, hyd]

private theorem step1exception52 {h o g g1 yd zd P wp m zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hcf, hchg, hcr1x0, hcr1x1, hdl, hep0, hg1c1x0, hg1c1x1, hg1c1x2, hh, hlo, hmp, ho, hpb2x1, hsc1x0, hsf, hwr, hyd]

private theorem step1exception53 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hlo, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1, hzd]

private theorem step1exception54 {o g1 P wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hH, hP, hcf, hchgLo, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hm, ho, hpeq, hsc0x1, hsf]

private theorem step1exception55 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1exception56 {a o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 1 ≤ a) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hH, ha, hcf, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x1, hg1c2x2, hlo, hloss, hmp, hpb0x1, hpe1x0, hpeq, hsc1x1, hsf, hwr]

private theorem step1exception57 {a h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 1 ≤ a) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, hcf, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hh, hlo, hloss, hmp, hpb1x1, hpe1x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1exception58 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step1exception59 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1exception60 {o g g1 yd P wp m zz e2 k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg : 0 ≤ g) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb0x1 : pb = 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hcf, hchgLo, hcr1x0, hdl, hep0, hg, hg1c2x0, hg1c2x2, hlo, hm, hmp, ho, hpb0x1, hsf, hyd]

private theorem step1exception61 {h o g g1 yd zd P wp m zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hcf, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, hmp, ho, hpb1x1, hsc1x0, hsf, hwr, hyd]

private theorem step1exception62 {h o g g1 yd zd P wp m zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hcf, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, hmp, ho, hpb2x1, hsc1x0, hsf, hwr, hyd]

private theorem step1exception63 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1exception64 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hlo, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1, hzd]

private theorem step1exception65 {o g1 zd wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (ho : 0 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway2x0, hchg, hdeq, hdl, hep0, hg1c0x0, hg1c0x1, hlo, hm, ho, hratio, hsf, hwp]

private theorem step1exception66 {o g1 zd wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (ho : 0 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway2x0, hchg, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hlo, hm, ho, hratio, hsf, hwp]

private theorem step1exception67 {o g1 zd wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchgLo : g1 - H ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (ho : 0 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway2x0, hchgLo, hdeq, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hm, ho, hratio, hsf, hwp]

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
    (hres : 0 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az)
    (lg : ℤ) (hlo : -H ≤ 4 * lg)
    (heven : 16 * az ≤ 5 * H ∨ 7 * H ≤ 16 * az ∨ 0 ≤ lg)
    (haway : 0 ≤ lg ∨ H ≤ 4 * (4 * az - zd) ∨ 4 * (4 * az - zd) ≤ -H)
    (hnear : g1 = 0 ∨ 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H ∨ 4 * (g1 + yd - wp) ≤ 3 * H ∨ H ≤ lg) :
    10000 * (g1 - R) ≤ 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) := by
  by_contra! bad
  have badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (0) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; omega
  rcases haway with haway0x0 | haway1x0 | haway2x0
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step1exception0 badI hDeq hP haway0x0 hcf hchg hdl hep0 hg1c0x0 hg1c0x1 hloss hm ho hpeq hsc0x1 hsf
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1exception1 badI hDeq hP haway0x0 hcf hchg hdl hep0 hff hg hg1c0x0 hg1c0x1 hh hloss ho hpe0x1 hpeq hsc1x1 hsf hwr hyy1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step1exception2 badI hDeq hP haway0x0 hcf hchg hdl hep0 hg hg1c0x0 hg1c0x1 hm hmp ho hpb0x1 hsf
          · exact step1exception3 badI hDeq hP haway0x0 hcf hchg hdl hep0 hg1c0x0 hg1c0x1 hh hm hmp ho hpb1x1 hsf hwr
          · exact step1exception4 badI hDeq hP haway0x0 hcf hchg hdl hep0 hff hg1c0x0 hg1c0x1 hh hmp hpb2x0 hpb2x1 hpe1x0 hsf hwp hwr hyy1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
        · exact step1exception5 hH hg1c1x0 hnear0x0
        · exact step1exception6 badI hDeq hH hP hVeq ha haway0x0 hcf hchg hdeq hg1c1x0 hg1c1x2 hloss hnear1x0 ho hpeq hres hsc0x1 hsf hzd
        · exact step1exception7 badI hDeq hH haway0x0 hchg hdl hep0 hg1c1x0 hg1c1x2 hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
        · exact step1exception8 badI hDeq hP hcf hchg hdl hep0 hg1c1x0 hg1c1x2 hloss hm hnear3x0 ho hpeq hsc0x1 hsf
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
            · exact step1exception5 hH hg1c1x0 hnear0x0
            · exact step1exception9 badI hDeq hH hVeq ha haway0x0 hchg hcr0x0 hdeq hep0 hg1c1x0 hg1c1x2 hloss hmcap hnear1x0 hpe0x0 hpeq hres hsc1x1 hsf hwr hzd
            · exact step1exception10 badI hDeq hH haway0x0 hchg hcr0x0 hdl hep0 hg1c1x0 hg1c1x2 hloss hnear2x0 ho hpe0x0 hpeq hsc1x1 hsf hwr hyd hzd
            · exact step1exception11 badI hDeq hchg hcr0x0 hdl hep0 hg1c1x0 hg1c1x2 hloss hnear3x0 hpe0x0 hpeq hsc1x0 hsc1x1 hsf hwr hzd
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · rcases hrg with hrg0x0 | hrg1x0
              · exact step1exception12 badI hDeq hH hSeq hVeq ha haway0x0 hchg hcr0x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hloss hpe1x0 hpeq hratio hrg0x0 hsc1x1 hsf hwr hzd
              · exact step1exception13 badI hDeq hSeq hVeq ha haway0x0 hcf hchg hcr0x0 hdeq hg1c1x0 hg1c1x1 hg1c1x2 hloss hmp hpb0x1 hpe1x0 hpeq hratio hres hrg1x0 hsc1x1 hsf hwr
            · rcases hrg with hrg0x0 | hrg1x0
              · exact step1exception12 badI hDeq hH hSeq hVeq ha haway0x0 hchg hcr0x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hloss hpe1x0 hpeq hratio hrg0x0 hsc1x1 hsf hwr hzd
              · exact step1exception14 badI hDeq hH hSeq hVeq ha haway0x0 hcf hchg hcr0x0 hdeq hep0 hg1c1x0 hg1c1x1 hg1c1x2 hh hloss hmp hpb1x1 hpe1x0 hpeq hratio hrg1x0 hsc1x1 hsf hwr
            · rcases hrg with hrg0x0 | hrg1x0
              · exact step1exception12 badI hDeq hH hSeq hVeq ha haway0x0 hchg hcr0x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hloss hpe1x0 hpeq hratio hrg0x0 hsc1x1 hsf hwr hzd
              · exact step1exception15 badI hDeq hH hSeq hVeq haway0x0 hcf hchg hcr0x0 hdeq hep0 hg1c1x0 hg1c1x2 hh hloss hmp hpb2x0 hpb2x1 hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1exception16 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step1exception17 badI hDeq hH haway0x0 hcf hchg hcr1x0 hcr1x1 hdl hep0 hg1c1x0 hg1c1x1 hg1c1x2 hm hmp ho hpb0x1 hsf hyd
            · exact step1exception18 badI hDeq hH haway0x0 hcf hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hmcap hmp ho hpb1x1 hpe1x0 hsf hwr hyd hyy1
            · exact step1exception19 badI hDeq hH haway0x0 hcf hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hmcap hmp ho hpb2x1 hpe1x0 hsf hwr hyd hyy1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1exception20 badI hDeq hH haway0x0 hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · exact step1exception21 badI hDeq hH haway0x0 hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1 hzd
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step1exception22 badI hDeq hH hP haway0x0 hcf hchgLo hdl hep0 hg1c2x0 hg1c2x2 hloss hm ho hpeq hsc0x1 hsf
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1exception23 badI hDeq hH haway0x0 hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hpe0x0 hpeq hsc1x1 hsf hwr hzd
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step1exception24 badI hDeq hH ha haway0x0 hcf hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x1 hg1c2x2 hloss hmp hpb0x1 hpe1x0 hpeq hsc1x1 hsf hwr
            · exact step1exception25 badI hDeq hH ha haway0x0 hcf hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hh hloss hmp hpb1x1 hpe1x0 hpeq hsc1x1 hsf hwr hzd
            · exact step1exception26 badI hDeq hH haway0x0 hcf hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hh hloss hmp hpb2x0 hpb2x1 hpeq hsc1x1 hsf hwr hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1exception27 badI hDeq hH haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step1exception28 badI hDeq hH haway0x0 hcf hchgLo hcr1x0 hdl hep0 hg hg1c2x0 hg1c2x2 hm hmp ho hpb0x1 hsf hyd
            · exact step1exception29 badI hDeq hH haway0x0 hcf hchgLo hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hmcap hmp ho hpb1x1 hpe1x0 hsf hwr hyd hyy1
            · exact step1exception30 badI hDeq hH haway0x0 hcf hchgLo hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hmcap hmp ho hpb2x1 hpe1x0 hsf hwr hyd hyy1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1exception31 badI hDeq hH haway0x0 hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · exact step1exception32 badI hDeq hH haway0x0 hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1 hzd
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step1exception33 badI hDeq hH hVeq ha haway1x0 hchg hdeq hff hg1c0x0 hg1c0x1 hh hlo hloss hpeq hratio hres hsc0x1 hsf hwp hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1exception34 badI hDeq hH hVeq ha haway1x0 hchg hdeq hep0 hff hg1c0x0 hg1c0x1 hh hlo hloss hpe0x0 hpe0x1 hpeq hratio hres hsc1x1 hsf hwp hyy1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step1exception35 badI hDeq hVeq ha haway1x0 hcf hchg hdeq hdl hep0 hg1c0x0 hg1c0x1 hlo hloss hmcap hmp hpb0x1 hpe1x0 hpeq hratio hres hsc1x1 hsf hwr
          · exact step1exception36 badI hDeq hP hVeq ha haway1x0 hcf hchg hdeq hdl hep0 hg1c0x0 hg1c0x1 hh hlo hloss hmp ho hpb1x1 hpe1x0 hpeq hratio hres hsc1x1 hsf hwr
          · exact step1exception37 badI hDeq hH hP hVeq ha haway1x0 hcf hchg hdeq hep0 hg1c0x0 hg1c0x1 hh hlo hloss hmp ho hpb2x1 hpe1x0 hpeq hratio hres hsc1x1 hsf hwr
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step1exception38 badI hDeq hH hP hVeq ha haway1x0 hcf hchg hdeq hff hg1c1x0 hg1c1x2 hh hlo hloss hpeq hratio hres hsc0x1 hsf hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step1exception39 badI hDeq hH hP hVeq haway1x0 hcf hchg hcr0x0 hdeq hep0 hff hg1c1x0 hg1c1x2 hh hlo hloss ho hpe0x0 hpeq hratio hres hsc1x1 hsf hwr hyy1 hzd
          · exact step1exception40 badI hDeq hH hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hlo hm ho hpe0x1 hsf hyd hyy1
          · exact step1exception41 badI hDeq hH hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · rcases heven with heven0x0 | heven1x0 | heven2x0
            · exact step1exception42 badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq hdl hep0 heven0x0 hg1c1x0 hg1c1x2 hlo hloss hpe1x0 hpeq hratio hsc1x1 hsf hwr hzd
            · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
              · exact step1exception43 badI hDeq hSeq hVeq ha hcf hchg hcr0x0 hdeq heven1x0 hg1c1x0 hg1c1x1 hg1c1x2 hlo hloss hmp hpb0x1 hpe1x0 hpeq hratio hres hsc1x1 hsf hwr
              · exact step1exception44 badI hDeq hSeq hVeq ha hcf hchg hcr0x0 hdeq hep0 heven1x0 hg1c1x0 hg1c1x1 hg1c1x2 hh hlo hloss hmp hpb1x1 hpe1x0 hpeq hratio hres hsc1x1 hsf hwr
              · exact step1exception45 badI hDeq hH hSeq hVeq ha hcf hchg hcr0x0 hdeq hep0 heven1x0 hg1c1x0 hg1c1x1 hg1c1x2 hh hlo hloss hmp hpb2x1 hpe1x0 hpeq hratio hsc1x1 hsf hwr
            · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
              · rcases hrg with hrg0x0 | hrg1x0
                · exact step1exception46 badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq hdl hep0 heven2x0 hg1c1x0 hg1c1x2 hloss hpe1x0 hpeq hratio hrg0x0 hsc1x1 hsf hwr hzd
                · exact step1exception47 badI hDeq hSeq hVeq ha hcf hchg hcr0x0 hdeq heven2x0 hg1c1x0 hg1c1x1 hg1c1x2 hloss hmp hpb0x1 hpe1x0 hpeq hratio hres hrg1x0 hsc1x1 hsf hwr
              · rcases hrg with hrg0x0 | hrg1x0
                · exact step1exception46 badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq hdl hep0 heven2x0 hg1c1x0 hg1c1x2 hloss hpe1x0 hpeq hratio hrg0x0 hsc1x1 hsf hwr hzd
                · exact step1exception48 badI hDeq hH hSeq hVeq ha hcf hchg hcr0x0 hdeq hep0 heven2x0 hg1c1x0 hg1c1x1 hg1c1x2 hh hloss hmp hpb1x1 hpe1x0 hpeq hratio hrg1x0 hsc1x1 hsf hwr
              · rcases hrg with hrg0x0 | hrg1x0
                · exact step1exception46 badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq hdl hep0 heven2x0 hg1c1x0 hg1c1x2 hloss hpe1x0 hpeq hratio hrg0x0 hsc1x1 hsf hwr hzd
                · exact step1exception49 badI hDeq hH hSeq hVeq hcf hchg hcr0x0 hdeq hep0 heven2x0 hg1c1x0 hg1c1x2 hh hloss hmp hpb2x0 hpb2x1 hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step1exception50 badI hDeq hH hcf hchg hcr1x0 hcr1x1 hdl hep0 hg1c1x0 hg1c1x1 hg1c1x2 hlo hm hmp ho hpb0x1 hsf hyd
            · exact step1exception51 badI hDeq hH hcf hchg hcr1x0 hcr1x1 hdl hep0 hg1c1x0 hg1c1x1 hg1c1x2 hh hlo hmp ho hpb1x1 hsc1x0 hsf hwr hyd
            · exact step1exception52 badI hDeq hH hcf hchg hcr1x0 hcr1x1 hdl hep0 hg1c1x0 hg1c1x1 hg1c1x2 hh hlo hmp ho hpb2x1 hsc1x0 hsf hwr hyd
          · exact step1exception53 badI hDeq hH hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x2 hh hlo hmcap ho hpe1x0 hsf hwr hyd hyy1 hzd
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step1exception54 badI hDeq hH hP hcf hchgLo hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hm ho hpeq hsc0x1 hsf
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1exception55 badI hDeq hH hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap hpe0x0 hpeq hsc1x1 hsf hwr hzd
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step1exception56 badI hDeq hH ha hcf hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x1 hg1c2x2 hlo hloss hmp hpb0x1 hpe1x0 hpeq hsc1x1 hsf hwr
            · exact step1exception57 badI hDeq hH ha hcf hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hh hlo hloss hmp hpb1x1 hpe1x0 hpeq hsc1x1 hsf hwr hzd
            · exact step1exception58 badI hDeq hH hcf hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hh hlo hloss hmp hpb2x0 hpb2x1 hpeq hsc1x1 hsf hwr hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1exception59 badI hDeq hH hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step1exception60 badI hDeq hH hcf hchgLo hcr1x0 hdl hep0 hg hg1c2x0 hg1c2x2 hlo hm hmp ho hpb0x1 hsf hyd
            · exact step1exception61 badI hDeq hH hcf hchgLo hcr1x0 hcr1x1 hdl hep0 hg1c2x0 hg1c2x1 hg1c2x2 hh hlo hmp ho hpb1x1 hsc1x0 hsf hwr hyd
            · exact step1exception62 badI hDeq hH hcf hchgLo hcr1x0 hcr1x1 hdl hep0 hg1c2x0 hg1c2x1 hg1c2x2 hh hlo hmp ho hpb2x1 hsc1x0 hsf hwr hyd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1exception63 badI hDeq hH hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · exact step1exception64 badI hDeq hH hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x2 hh hlo hmcap ho hpe1x0 hsf hwr hyd hyy1 hzd
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · exact step1exception65 badI hDeq hH hSeq hVeq haway2x0 hchg hdeq hdl hep0 hg1c0x0 hg1c0x1 hlo hm ho hratio hsf hwp
    · exact step1exception66 badI hDeq hH hSeq hVeq haway2x0 hchg hdeq hdl hep0 hg1c1x0 hg1c1x2 hlo hm ho hratio hsf hwp
    · exact step1exception67 badI hDeq hH hSeq hVeq haway2x0 hchgLo hdeq hdl hep0 hg1c2x0 hg1c2x2 hlo hm ho hratio hsf hwp


private theorem step1three0 {a h o g1 wp yy zz e2 k loss R fw x sc chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hpeq : fw = wp + (R - g1)) (hres : 18 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step1three1 {a h o g1 wp m yy zz e2 th k R x sc ep chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 2 ≤ h) (hmcap : m + 4 ≤ 2 * th) (hpe0x1 : ep ≤ a + 2 * R) (hres : 18 ≤ a + zz + 4 * sc) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, haway0x0, hchg, hep0, hff, hg1c0x0, hg1c0x1, hh, hmcap, hpe0x1, hres, hsc1x0, hsf, hwp, hyy1]

private theorem step1three2 {a h o g g1 P wp m yy zz e2 th k R x ep pb chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (ha : a = 1) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 2 ≤ h) (hmcap : m + 4 ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb0x1 : pb = 0) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, ha, haway0x0, hcf, hchg, hdl, hep0, hff, hg1c0x0, hg1c0x1, hh, hmcap, hmp, hpb0x1, hsc1x0, hsf, hwp, hwr, hyy1]

private theorem step1three3 {a h o g g1 P wp m zz e2 th k R x ep pb chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (ha : a = 1) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 2 ≤ h) (hmcap : m + 4 ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, ha, haway0x0, hcf, hchg, hdl, hep0, hg1c0x0, hg1c0x1, hh, hmcap, hmp, hpb1x1, hpe1x0, hsc1x0, hsf, hwr]

private theorem step1three4 {a h o g g1 P wp m yy zz e2 th k R x sc ep pb chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 2 ≤ h) (hmcap : m + 4 ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hres : 18 ≤ a + zz + 4 * sc) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, haway0x0, hcf, hchg, hep0, hff, hg1c0x0, hg1c0x1, hh, hmcap, hmp, hpb2x1, hpe1x0, hres, hsf, hwp, hwr, hyy1]

private theorem step1three5 {a h o g1 zd wp yy zz e2 k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 18 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hVeq, ha, haway1x0, hchg, hdeq, hff, hg1c0x0, hg1c0x1, hh, hlo, hloss, hpeq, hratio, hres, hsc0x1, hsf, hwp, hyy1]

private theorem step1three6 {a h o g1 zd wp m yy zz e2 th k kr R x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m + 4 ≤ 2 * th) (hpe0x1 : ep ≤ a + 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 18 ≤ a + zz + 4 * sc) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hVeq, ha, haway1x0, hchg, hdeq, hep0, hff, hg1c0x0, hg1c0x1, hh, hlo, hmcap, hpe0x1, hratio, hres, hsc1x0, hsf, hwp, hyy1]

private theorem step1three7 {a o g g1 zd P wp m zz e2 th k kr R x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hlo : -H ≤ 4 * lg) (hmcap : m + 4 ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 18 ≤ a + zz + 4 * sc) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hVeq, ha, haway1x0, hcf, hchg, hdeq, hdl, hep0, hg1c0x0, hg1c0x1, hlo, hmcap, hmp, hpb0x1, hpe1x0, hratio, hres, hsc1x0, hsf, hwr]

private theorem step1three8 {a h o g g1 zd P wp m zz e2 th k kr R x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m + 4 ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 18 ≤ a + zz + 4 * sc) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hVeq, ha, haway1x0, hcf, hchg, hdeq, hdl, hep0, hg1c0x0, hg1c0x1, hh, hlo, hmcap, hmp, hpb1x1, hpe1x0, hratio, hres, hsc1x0, hsf, hwr]

private theorem step1three9 {a h o g g1 zd P wp m yy zz e2 th k kr R x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m + 4 ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 18 ≤ a + zz + 4 * sc) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hVeq, ha, haway1x0, hcf, hchg, hdeq, hep0, hff, hg1c0x0, hg1c0x1, hh, hlo, hmcap, hmp, hpb2x1, hpe1x0, hratio, hres, hsf, hwp, hwr, hyy1]

private theorem step1three10 {a h o g1 zd wp yy zz e2 k kr R x Vv sc chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 18 ≤ a + zz + 4 * sc) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway2x0, hchg, hdeq, hff, hg1c0x0, hg1c0x1, hh, hlo, hratio, hres, hsf, hwp, hyy1]

private theorem step1three11 {g1 H : ℤ} (hH : 16 ≤ H) (hg1c1x0 : g1 = H) (hnear0x0 : g1 = 0) : False := by
  linarith only [hH, hg1c1x0, hnear0x0]

private theorem step1three12 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hmcap : m + 4 ≤ 2 * th) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpeq : fw = wp + (R - g1)) (hres : 18 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hVeq, ha, hchg, hcr0x0, hdeq, hg1c1x0, hg1c1x2, hlo, hloss, hm, hmcap, hnear1x0, hpeq, hres, hsc0x1, hsf, hwr, hzd]

private theorem step1three13 {a h o g1 yd wp m yy zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 1) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchg, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hlo, hloss, hm, hnear2x0, hpeq, hsc0x1, hsf, hyd, hyy1]

private theorem step1three14 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hmcap : m + 4 ≤ 2 * th) (hnear3x0 : H ≤ lg) (hpeq : fw = wp + (R - g1)) (hres : 18 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchg, hcr0x0, hg1c1x0, hg1c1x2, hloss, hm, hmcap, hnear3x0, hpeq, hres, hsc0x1, hsf, hwr, hzd]

private theorem step1three15 {a h o g1 yd wp m yy zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 1) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hlo, hloss, hm, hpeq, hsc0x1, hsf, hyd, hyy1]

private theorem step1three16 {a h o g g1 yd zd wp m yy zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 1) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hlo, hloss, hm, hpeq, hsc0x1, hsf, hyd, hyy1]

private theorem step1three17 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hres : 18 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hVeq, ha, hchg, hcr0x0, hdeq, hep0, hg1c1x0, hg1c1x2, hlo, hloss, hmcap, hnear1x0, hpe0x0, hpeq, hres, hsc1x1, hsf, hwr, hzd]

private theorem step1three18 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 1) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, hchg, hcr0x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hlo, hloss, hnear2x0, hpe0x0, hpeq, hsc1x1, hsf, hwr, hyd, hyy1, hzd]

private theorem step1three19 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hnear3x0 : H ≤ lg) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hchg, hcr0x0, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hnear3x0, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1three20 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 18 ≤ a + zz + 4 * sc) (hrg0x0 : 16 * az ≤ 5 * H) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, ha, hchg, hcr0x0, hdeq, hg1c1x0, hg1c1x2, hlo, hloss, hmcap, hpe1x0, hpeq, hratio, hres, hrg0x0, hsc1x1, hsf, hwr, hzd]

private theorem step1three21 {H az : ℤ} (hH : 16 ≤ H) (heven0x0 : 16 * az ≤ 5 * H) (hrg1x0 : 6 * H ≤ 16 * az) : False := by
  linarith only [hH, heven0x0, hrg1x0]

private theorem step1three22 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (heven1x0 : 7 * H ≤ 16 * az) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 18 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, ha, hchg, hcr0x0, hdeq, heven1x0, hg1c1x0, hg1c1x2, hlo, hloss, hmcap, hpe1x0, hpeq, hratio, hres, hsc1x1, hsf, hwr, hzd]

private theorem step1three23 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (heven2x0 : 0 ≤ lg) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 18 ≤ a + zz + 4 * sc) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, ha, hchg, hcr0x0, hdeq, heven2x0, hg1c1x0, hg1c1x2, hloss, hmcap, hpe1x0, hpeq, hratio, hres, hrg1x0, hsc1x1, hsf, hwr, hzd]

private theorem step1three24 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1three25 {o g g1 yd zd P wp m zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb0x1 : pb = 0) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hcf, hchg, hcr1x0, hcr1x1, hdl, hep0, hg1c1x0, hg1c1x1, hg1c1x2, hlo, hmp, ho, hpb0x1, hsc1x0, hsf, hwr, hyd]

private theorem step1three26 {a h o g g1 yd P wp m yy zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m + 4 ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hlo, hmcap, hmp, hpb1x1, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1three27 {a h o g g1 yd P wp m yy zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m + 4 ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hlo, hmcap, hmp, hpb2x1, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1three28 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1three29 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 1) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m + 4 ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hlo, hmcap, hpe1x0, hsf, hwr, hyd, hyy1, hzd]

private theorem step1three30 {a h o g1 P wp m yy zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (ha : a = 1) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hP, ha, hcf, hchgLo, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hlo, hloss, hm, hpeq, hsc0x1, hsf, hyy1]

private theorem step1three31 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1three32 {a o g g1 zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 1) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, hpe1x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1three33 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1three34 {o g g1 yd zd P wp m zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb0x1 : pb = 0) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hcf, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hg1c2x0, hg1c2x1, hg1c2x2, hlo, hmp, ho, hpb0x1, hsc1x0, hsf, hwr, hyd]

private theorem step1three35 {a h o g g1 yd P wp m yy zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 1) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m + 4 ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hcf, hchgLo, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hlo, hmcap, hmp, hpb1x1, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1three36 {a h o g g1 yd P wp m yy zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 1) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m + 4 ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hcf, hchgLo, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hlo, hmcap, hmp, hpb2x1, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1three37 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1three38 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 1) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m + 4 ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hlo, hmcap, hpe1x0, hsf, hwr, hyd, hyy1, hzd]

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
    (hres : 18 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az)
    (lg : ℤ) (hlo : -H ≤ 4 * lg)
    (heven : 16 * az ≤ 5 * H ∨ 7 * H ≤ 16 * az ∨ 0 ≤ lg)
    (haway : 0 ≤ lg ∨ H ≤ 4 * (4 * az - zd) ∨ 4 * (4 * az - zd) ≤ -H)
    (hnear : g1 = 0 ∨ 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H ∨ 4 * (g1 + yd - wp) ≤ 3 * H ∨ H ≤ lg) :
    10000 * (g1 - R) ≤ 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) := by
  by_contra! bad
  have badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (-20515) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases haway with haway0x0 | haway1x0 | haway2x0
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step1three0 badI hDeq hSeq ha haway0x0 hchg hff hg1c0x0 hg1c0x1 hh hloss hpeq hres hsc0x1 hsf hwp hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1three1 badI hDeq hSeq ha haway0x0 hchg hep0 hff hg1c0x0 hg1c0x1 hh hmcap hpe0x1 hres hsc1x0 hsf hwp hyy1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step1three2 badI hDeq ha haway0x0 hcf hchg hdl hep0 hff hg1c0x0 hg1c0x1 hh hmcap hmp hpb0x1 hsc1x0 hsf hwp hwr hyy1
          · exact step1three3 badI hDeq ha haway0x0 hcf hchg hdl hep0 hg1c0x0 hg1c0x1 hh hmcap hmp hpb1x1 hpe1x0 hsc1x0 hsf hwr
          · exact step1three4 badI hDeq hSeq ha haway0x0 hcf hchg hep0 hff hg1c0x0 hg1c0x1 hh hmcap hmp hpb2x1 hpe1x0 hres hsf hwp hwr hyy1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step1three5 badI hDeq hH hVeq ha haway1x0 hchg hdeq hff hg1c0x0 hg1c0x1 hh hlo hloss hpeq hratio hres hsc0x1 hsf hwp hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1three6 badI hDeq hH hVeq ha haway1x0 hchg hdeq hep0 hff hg1c0x0 hg1c0x1 hh hlo hmcap hpe0x1 hratio hres hsc1x0 hsf hwp hyy1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step1three7 badI hDeq hVeq ha haway1x0 hcf hchg hdeq hdl hep0 hg1c0x0 hg1c0x1 hlo hmcap hmp hpb0x1 hpe1x0 hratio hres hsc1x0 hsf hwr
          · exact step1three8 badI hDeq hVeq ha haway1x0 hcf hchg hdeq hdl hep0 hg1c0x0 hg1c0x1 hh hlo hmcap hmp hpb1x1 hpe1x0 hratio hres hsc1x0 hsf hwr
          · exact step1three9 badI hDeq hH hVeq ha haway1x0 hcf hchg hdeq hep0 hff hg1c0x0 hg1c0x1 hh hlo hmcap hmp hpb2x1 hpe1x0 hratio hres hsf hwp hwr hyy1
    · exact step1three10 badI hDeq hH hSeq hVeq ha haway2x0 hchg hdeq hff hg1c0x0 hg1c0x1 hh hlo hratio hres hsf hwp hyy1
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
        · exact step1three11 hH hg1c1x0 hnear0x0
        · exact step1three12 badI hDeq hH hVeq ha hchg hcr0x0 hdeq hg1c1x0 hg1c1x2 hlo hloss hm hmcap hnear1x0 hpeq hres hsc0x1 hsf hwr hzd
        · exact step1three13 badI hDeq hH ha hchg hdl hep0 hff hg1c1x0 hg1c1x2 hh hlo hloss hm hnear2x0 hpeq hsc0x1 hsf hyd hyy1
        · exact step1three14 badI hDeq hSeq ha hchg hcr0x0 hg1c1x0 hg1c1x2 hloss hm hmcap hnear3x0 hpeq hres hsc0x1 hsf hwr hzd
      · exact step1three15 badI hDeq hH ha hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hlo hloss hm hpeq hsc0x1 hsf hyd hyy1
      · exact step1three16 badI hDeq hH ha hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x2 hh hlo hloss hm hpeq hsc0x1 hsf hyd hyy1
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
          · exact step1three11 hH hg1c1x0 hnear0x0
          · exact step1three17 badI hDeq hH hVeq ha hchg hcr0x0 hdeq hep0 hg1c1x0 hg1c1x2 hlo hloss hmcap hnear1x0 hpe0x0 hpeq hres hsc1x1 hsf hwr hzd
          · exact step1three18 badI hDeq hH ha hchg hcr0x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hlo hloss hnear2x0 hpe0x0 hpeq hsc1x1 hsf hwr hyd hyy1 hzd
          · exact step1three19 badI hDeq hchg hcr0x0 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hnear3x0 hpe0x0 hpeq hsc1x1 hsf hwr hzd
        · rcases hrg with hrg0x0 | hrg1x0
          · exact step1three20 badI hDeq hSeq hVeq ha hchg hcr0x0 hdeq hg1c1x0 hg1c1x2 hlo hloss hmcap hpe1x0 hpeq hratio hres hrg0x0 hsc1x1 hsf hwr hzd
          · rcases heven with heven0x0 | heven1x0 | heven2x0
            · exact step1three21 hH heven0x0 hrg1x0
            · exact step1three22 badI hDeq hSeq hVeq ha hchg hcr0x0 hdeq heven1x0 hg1c1x0 hg1c1x2 hlo hloss hmcap hpe1x0 hpeq hratio hres hsc1x1 hsf hwr hzd
            · exact step1three23 badI hDeq hSeq hVeq ha hchg hcr0x0 hdeq heven2x0 hg1c1x0 hg1c1x2 hloss hmcap hpe1x0 hpeq hratio hres hrg1x0 hsc1x1 hsf hwr hzd
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1three24 badI hDeq hH hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step1three25 badI hDeq hH hcf hchg hcr1x0 hcr1x1 hdl hep0 hg1c1x0 hg1c1x1 hg1c1x2 hlo hmp ho hpb0x1 hsc1x0 hsf hwr hyd
          · exact step1three26 badI hDeq hH ha hcf hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hlo hmcap hmp hpb1x1 hpe1x0 hsf hwr hyd hyy1
          · exact step1three27 badI hDeq hH ha hcf hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hlo hmcap hmp hpb2x1 hpe1x0 hsf hwr hyd hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1three28 badI hDeq hH hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
        · exact step1three29 badI hDeq hH ha hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x2 hh hlo hmcap hpe1x0 hsf hwr hyd hyy1 hzd
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact step1three30 badI hDeq hH hP ha hcf hchgLo hdl hep0 hff hg1c2x0 hg1c2x2 hh hlo hloss hm hpeq hsc0x1 hsf hyy1
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1three31 badI hDeq hH hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap hpe0x0 hpeq hsc1x1 hsf hwr hzd
        · exact step1three32 badI hDeq hH ha hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap hpe1x0 hpeq hsc1x1 hsf hwr hzd
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1three33 badI hDeq hH hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step1three34 badI hDeq hH hcf hchgLo hcr1x0 hcr1x1 hdl hep0 hg1c2x0 hg1c2x1 hg1c2x2 hlo hmp ho hpb0x1 hsc1x0 hsf hwr hyd
          · exact step1three35 badI hDeq hH ha hcf hchgLo hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hlo hmcap hmp hpb1x1 hpe1x0 hsf hwr hyd hyy1
          · exact step1three36 badI hDeq hH ha hcf hchgLo hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hlo hmcap hmp hpb2x1 hpe1x0 hsf hwr hyd hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1three37 badI hDeq hH hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
        · exact step1three38 badI hDeq hH ha hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x2 hh hlo hmcap hpe1x0 hsf hwr hyd hyy1 hzd


private theorem step1one0 {o g1 P wp m zz e2 k loss R fw x ep chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hdl, hep0, hg1c0x0, hg1c0x1, hloss, hm, ho, hpeq, hsc0x1, hsf]

private theorem step1one1 {a h o g1 P wp m yy zz e2 k R x ep chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hm : 0 ≤ m) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hdl, hep0, hff, hg1c0x0, hg1c0x1, hh, hm, hpe0x1, hsf, hwp, hyy1]

private theorem step1one2 {o g g1 P wp m zz e2 th k R x ep pb chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (ho : -1 ≤ o) (hpb0x1 : pb = 0) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hdl, hep0, hg1c0x0, hg1c0x1, hm, hmcap, hmp, ho, hpb0x1, hsf, hwr]

private theorem step1one3 {a h o g g1 P wp m yy zz e2 th k R x ep pb chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hdl, hep0, hff, hg1c0x0, hg1c0x1, hh, hmcap, hmp, hpb1x1, hpe1x0, hsf, hwp, hwr, hyy1]

private theorem step1one4 {a h o g g1 P wp m yy zz e2 th k R x ep pb chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hdl, hep0, hff, hg1c0x0, hg1c0x1, hh, hmcap, hmp, hpb2x1, hpe1x0, hsf, hwp, hwr, hyy1]

private theorem step1one5 {g1 H : ℤ} (hH : 16 ≤ H) (hg1c1x0 : g1 = H) (hnear0x0 : g1 = 0) : False := by
  linarith only [hH, hg1c1x0, hnear0x0]

private theorem step1one6 {a o g1 zd P wp m zz e2 k kr loss R fw x Vv sc ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hres : -10 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hP, hVeq, ha, haway0x0, hcf, hchg, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hm, hnear1x0, ho, hpeq, hres, hsc0x1, hsf, hzd]

private theorem step1one7 {o g1 yd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hm, hnear2x0, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step1one8 {o g1 P wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear3x0 : H ≤ lg) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, hcf, hchg, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hm, hnear3x0, ho, hpeq, hsc0x1, hsf]

private theorem step1one9 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hres : -10 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hVeq, ha, haway0x0, hchg, hcr0x0, hdeq, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hnear1x0, hpe0x0, hpeq, hres, hsc1x1, hsf, hwr, hzd]

private theorem step1one10 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : -1 ≤ o) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr0x0, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hnear2x0, ho, hpe0x0, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step1one11 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hnear3x0 : H ≤ lg) (ho : -1 ≤ o) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hP, hcf, hchg, hcr0x0, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hnear3x0, ho, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1one12 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -10 ≤ a + zz + 4 * sc) (hrg0x0 : 16 * az ≤ 5 * H) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  rcases (show sc ≤ (-3) ∨ (-2) ≤ sc by omega) with split1|split1
  · linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway0x0, hchg, hcr0x0, hdeq, hg1c1x0, hg1c1x2, hloss, hpe1x0, hpeq, hratio, hres, hrg0x0, hsc1x1, hsf, hwr, hzd, split1]
  · linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway0x0, hchg, hcr0x0, hdeq, hg1c1x0, hg1c1x2, hloss, hpe1x0, hpeq, hratio, hres, hrg0x0, hsc1x1, hsf, hwr, hzd, split1]

private theorem step1one13 {o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb0x1 : pb = 0) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway0x0, hcf, hchg, hcr0x0, hdeq, hg1c1x0, hg1c1x2, hloss, hmcap, hmp, hpb0x1, hpeq, hratio, hrg1x0, hsc1x1, hsf, hwr, hzd]

private theorem step1one14 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - 1 - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway0x0, hcf, hchg, hcr0x0, hdeq, hep0, hg1c1x0, hg1c1x1, hg1c1x2, hh, hloss, hmp, hpb1x1, hpe1x0, hpeq, hratio, hrg1x0, hsc1x1, hsf, hwr]

private theorem step1one15 {h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - 1 - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h - 1) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway0x0, hcf, hchg, hcr0x0, hdeq, hep0, hg1c1x0, hg1c1x2, hh, hloss, hmp, hpb2x0, hpb2x1, hpeq, hratio, hrg1x0, hsc1x1, hsf, hwr, hzd]

private theorem step1one16 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (ho : -1 ≤ o) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1one17 {o g g1 yd zd P wp m zz e2 k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hm : 0 ≤ m) (hmp : g - 1 - R - pb ≤ P) (ho : -1 ≤ o) (hpb0x1 : pb = 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchg, hcr1x0, hcr1x1, hdl, hep0, hg1c1x0, hg1c1x1, hg1c1x2, hm, hmp, ho, hpb0x1, hsf, hyd]

private theorem step1one18 {a h o g g1 yd P wp m yy zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (ho : -1 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hmcap, hmp, ho, hpb1x1, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1one19 {a h o g g1 yd P wp m yy zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (ho : -1 ≤ o) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hmcap, hmp, ho, hpb2x1, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1one20 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, haway0x0, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1one21 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, haway0x0, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hmcap, hpe1x0, hsf, hwr, hyd, hyy1, hzd]

private theorem step1one22 {o g1 P wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hH, hP, haway0x0, hcf, hchgLo, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hm, ho, hpeq, hsc0x1, hsf]

private theorem step1one23 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1one24 {o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb0x1 : pb = 0) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hmp, hpb0x1, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1one25 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - 1 - R - pb ≤ P) (hpb1x0 : 0 ≤ th - ep - h - 1) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hh, hloss, hmp, hpb1x0, hpb1x1, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1one26 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - 1 - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h - 1) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hh, hloss, hmp, hpb2x0, hpb2x1, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1one27 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (ho : -1 ≤ o) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1one28 {o g g1 yd P wp m zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (ho : -1 ≤ o) (hpb0x1 : pb = 0) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchgLo, hcr1x0, hdl, hep0, hg1c2x0, hg1c2x2, hm, hmcap, hmp, ho, hpb0x1, hsf, hwr, hyd]

private theorem step1one29 {a h o g g1 yd P wp m yy zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (ho : -1 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchgLo, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hmcap, hmp, ho, hpb1x1, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1one30 {a h o g g1 yd P wp m yy zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (ho : -1 ≤ o) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchgLo, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hmcap, hmp, ho, hpb2x1, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1one31 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, haway0x0, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1one32 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, haway0x0, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hmcap, hpe1x0, hsf, hwr, hyd, hyy1, hzd]

private theorem step1one33 {a h o g1 zd P wp m yy zz e2 k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -10 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hP, hVeq, haway1x0, hcf, hchg, hdeq, hdl, hep0, hff, hg1c0x0, hg1c0x1, hh, hlo, hloss, hm, ho, hpeq, hratio, hres, hsc0x1, hsf, hyy1]

private theorem step1one34 {a h o g1 zd P wp m yy zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -10 ≤ a + zz + 4 * sc) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hP, hVeq, haway1x0, hcf, hchg, hdeq, hep0, hff, hg1c0x0, hg1c0x1, hh, hlo, hm, hpe0x1, hratio, hres, hsf, hwp, hyy1]

private theorem step1one35 {a h o g g1 zd P wp m yy zz e2 th k kr R x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -10 ≤ a + zz + 4 * sc) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hP, hVeq, haway1x0, hcf, hchg, hdeq, hdl, hep0, hff, hg, hg1c0x0, hg1c0x1, hh, hlo, hmcap, hmp, hpb0x1, hpe1x0, hratio, hres, hsf, hwr, hyy1]

private theorem step1one36 {a h o g g1 zd P wp m yy zz e2 th k kr R x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hmp : g - 1 - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -10 ≤ a + zz + 4 * sc) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hP, hVeq, ha, haway1x0, hcf, hchg, hdeq, hep0, hff, hg, hg1c0x0, hg1c0x1, hh, hlo, hmp, hpb1x1, hpe1x0, hratio, hres, hsf, hwr, hyy1]

private theorem step1one37 {a h o g g1 zd P wp m yy zz e2 th k kr R x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpe1x0 : th - m - 1 - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -10 ≤ a + zz + 4 * sc) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hP, hVeq, haway1x0, hcf, hchg, hdeq, hdl, hep0, hff, hg1c0x0, hg1c0x1, hh, hlo, hmcap, hmp, hpb2x1, hpe1x0, hratio, hres, hsf, hwp, hwr, hyy1]

private theorem step1one38 {a h o g1 zd P wp yy zz e2 k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hff : a + h = 2 * o + yy) (hg1_0 : 0 ≤ g1) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -10 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hP, hVeq, ha, haway1x0, hcf, hchg, hdeq, hff, hg1_0, hg1c1x0, hg1c1x2, hh, hlo, hloss, hpeq, hratio, hres, hsc0x1, hsf, hyy1]

private theorem step1one39 {a h o g g1 zd wp m yy zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -10 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hVeq, haway1x0, hchg, hcr0x0, hdeq, hep0, hff, hg, hg1c1x0, hg1c1x2, hh, hlo, hloss, hmcap, hpe0x0, hpeq, hratio, hres, hsc1x1, hsf, hwr, hyy1, hzd]

private theorem step1one40 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1_0 : 0 ≤ g1) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -10 ≤ a + zz + 4 * sc) (hrg0x0 : 16 * az ≤ 5 * H) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  rcases (show sc ≤ (-3) ∨ (-2) ≤ sc by omega) with split1|split1
  · linarith only [badI, hDeq, hSeq, hVeq, ha, hchg, hcr0x0, hdeq, hg1_0, hg1c1x0, hg1c1x2, hlo, hloss, hpe1x0, hpeq, hratio, hres, hrg0x0, hsc1x1, hsf, hwr, hzd, split1]
  · linarith only [badI, hDeq, hSeq, hVeq, ha, hchg, hcr0x0, hdeq, hg1_0, hg1c1x0, hg1c1x2, hlo, hloss, hpe1x0, hpeq, hratio, hres, hrg0x0, hsc1x1, hsf, hwr, hzd, split1]

private theorem step1one41 {H az : ℤ} (hH : 16 ≤ H) (heven0x0 : 16 * az ≤ 5 * H) (hrg1x0 : 6 * H ≤ 16 * az) : False := by
  linarith only [hH, heven0x0, hrg1x0]

private theorem step1one42 {o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (heven1x0 : 7 * H ≤ 16 * az) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb0x1 : pb = 0) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, hcf, hchg, hcr0x0, hdeq, heven1x0, hg1c1x0, hg1c1x2, hlo, hloss, hmcap, hmp, hpb0x1, hpeq, hratio, hsc1x1, hsf, hwr, hzd]

private theorem step1one43 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (heven1x0 : 7 * H ≤ 16 * az) (hg1_0 : 0 ≤ g1) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmp : g - 1 - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, ha, hcf, hchg, hcr0x0, hdeq, hep0, heven1x0, hg1_0, hg1c1x0, hg1c1x1, hg1c1x2, hh, hlo, hloss, hmp, hpb1x1, hpe1x0, hpeq, hratio, hsc1x1, hsf, hwr]

private theorem step1one44 {h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (heven1x0 : 7 * H ≤ 16 * az) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmp : g - 1 - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h - 1) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, hcf, hchg, hcr0x0, hdeq, hep0, heven1x0, hg1c1x0, hg1c1x2, hh, hlo, hloss, hmp, hpb2x0, hpb2x1, hpeq, hratio, hsc1x1, hsf, hwr, hzd]

private theorem step1one45 {o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (heven2x0 : 0 ≤ lg) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb0x1 : pb = 0) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, hcf, hchg, hcr0x0, hdeq, heven2x0, hg1c1x0, hg1c1x2, hloss, hmcap, hmp, hpb0x1, hpeq, hratio, hrg1x0, hsc1x1, hsf, hwr, hzd]

private theorem step1one46 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (heven2x0 : 0 ≤ lg) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - 1 - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hcr0x0, hdeq, hep0, heven2x0, hg1c1x0, hg1c1x1, hg1c1x2, hh, hloss, hmp, hpb1x1, hpe1x0, hpeq, hratio, hrg1x0, hsc1x1, hsf, hwr]

private theorem step1one47 {h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (heven2x0 : 0 ≤ lg) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - 1 - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h - 1) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, hcf, hchg, hcr0x0, hdeq, hep0, heven2x0, hg1c1x0, hg1c1x2, hh, hloss, hmp, hpb2x0, hpb2x1, hpeq, hratio, hrg1x0, hsc1x1, hsf, hwr, hzd]

private theorem step1one48 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (ho : -1 ≤ o) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1one49 {o g g1 yd zd P wp m zz e2 k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (hmp : g - 1 - R - pb ≤ P) (ho : -1 ≤ o) (hpb0x1 : pb = 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hcf, hchg, hcr1x0, hcr1x1, hdl, hep0, hg1c1x0, hg1c1x1, hg1c1x2, hlo, hm, hmp, ho, hpb0x1, hsf, hyd]

private theorem step1one50 {a h o g g1 yd P wp m yy zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (ho : -1 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hlo, hmcap, hmp, ho, hpb1x1, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1one51 {a h o g g1 yd P wp m yy zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (ho : -1 ≤ o) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hlo, hmcap, hmp, ho, hpb2x1, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1one52 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hlo, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1one53 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hlo, hmcap, hpe1x0, hsf, hwr, hyd, hyy1, hzd]

private theorem step1one54 {o g1 P wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hH, hP, hcf, hchgLo, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hm, ho, hpeq, hsc0x1, hsf]

private theorem step1one55 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1one56 {o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb0x1 : pb = 0) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hcf, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, hmp, hpb0x1, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1one57 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmp : g - 1 - R - pb ≤ P) (hpb1x0 : 0 ≤ th - ep - h - 1) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hcf, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hh, hlo, hloss, hmp, hpb1x0, hpb1x1, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1one58 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmp : g - 1 - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h - 1) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hcf, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hh, hlo, hloss, hmp, hpb2x0, hpb2x1, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1one59 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (ho : -1 ≤ o) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1one60 {a h o g g1 yd P wp m yy zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb0x1 : pb = 0) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hcf, hchgLo, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hlo, hm, hmcap, hmp, hpb0x1, hsf, hwr, hyd, hyy1]

private theorem step1one61 {a h o g g1 yd P wp m yy zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (ho : -1 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hcf, hchgLo, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hlo, hmcap, hmp, ho, hpb1x1, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1one62 {a h o g g1 yd P wp m yy zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (ho : -1 ≤ o) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hcf, hchgLo, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hlo, hmcap, hmp, ho, hpb2x1, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1one63 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1one64 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hlo, hmcap, hpe1x0, hsf, hwr, hyd, hyy1, hzd]

private theorem step1one65 {o g1 zd wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (ho : -1 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway2x0, hchg, hdeq, hdl, hep0, hg1c0x0, hg1c0x1, hlo, hm, ho, hratio, hsf, hwp]

private theorem step1one66 {o g1 zd P wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (ho : -1 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hH, hP, hSeq, hVeq, haway2x0, hcf, hchg, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hlo, hm, ho, hratio, hsf]

private theorem step1one67 {o g1 zd P wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (ho : -1 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hH, hP, hSeq, hVeq, haway2x0, hcf, hchgLo, hdeq, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hm, ho, hratio, hsf]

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
    (hres : -10 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az)
    (lg : ℤ) (hlo : -H ≤ 4 * lg)
    (heven : 16 * az ≤ 5 * H ∨ 7 * H ≤ 16 * az ∨ 0 ≤ lg)
    (haway : 0 ≤ lg ∨ H ≤ 4 * (4 * az - zd) ∨ 4 * (4 * az - zd) ≤ -H)
    (hnear : g1 = 0 ∨ 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H ∨ 4 * (g1 + yd - wp) ≤ 3 * H ∨ H ≤ lg) :
    10000 * (g1 - R) ≤ 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) := by
  by_contra! bad
  have badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (20685) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; omega
  rcases haway with haway0x0 | haway1x0 | haway2x0
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step1one0 badI hDeq hP haway0x0 hcf hchg hdl hep0 hg1c0x0 hg1c0x1 hloss hm ho hpeq hsc0x1 hsf
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1one1 badI hDeq hP haway0x0 hcf hchg hdl hep0 hff hg1c0x0 hg1c0x1 hh hm hpe0x1 hsf hwp hyy1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step1one2 badI hDeq hP haway0x0 hcf hchg hdl hep0 hg1c0x0 hg1c0x1 hm hmcap hmp ho hpb0x1 hsf hwr
          · exact step1one3 badI hDeq hP haway0x0 hcf hchg hdl hep0 hff hg1c0x0 hg1c0x1 hh hmcap hmp hpb1x1 hpe1x0 hsf hwp hwr hyy1
          · exact step1one4 badI hDeq hP haway0x0 hcf hchg hdl hep0 hff hg1c0x0 hg1c0x1 hh hmcap hmp hpb2x1 hpe1x0 hsf hwp hwr hyy1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
        · exact step1one5 hH hg1c1x0 hnear0x0
        · exact step1one6 badI hDeq hP hVeq ha haway0x0 hcf hchg hdeq hdl hep0 hg1c1x0 hg1c1x2 hloss hm hnear1x0 ho hpeq hres hsc0x1 hsf hzd
        · exact step1one7 badI hDeq hH haway0x0 hchg hdl hep0 hg1c1x0 hg1c1x2 hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
        · exact step1one8 badI hDeq hP hcf hchg hdl hep0 hg1c1x0 hg1c1x2 hloss hm hnear3x0 ho hpeq hsc0x1 hsf
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
            · exact step1one5 hH hg1c1x0 hnear0x0
            · exact step1one9 badI hDeq hH hVeq ha haway0x0 hchg hcr0x0 hdeq hep0 hg1c1x0 hg1c1x2 hloss hmcap hnear1x0 hpe0x0 hpeq hres hsc1x1 hsf hwr hzd
            · exact step1one10 badI hDeq hH haway0x0 hchg hcr0x0 hdl hep0 hg1c1x0 hg1c1x2 hloss hnear2x0 ho hpe0x0 hpeq hsc1x1 hsf hwr hyd hzd
            · exact step1one11 badI hDeq hP hcf hchg hcr0x0 hdl hep0 hg1c1x0 hg1c1x2 hloss hnear3x0 ho hpe0x0 hpeq hsc1x1 hsf hwr hzd
          · rcases hrg with hrg0x0 | hrg1x0
            · exact step1one12 badI hDeq hH hSeq hVeq ha haway0x0 hchg hcr0x0 hdeq hg1c1x0 hg1c1x2 hloss hpe1x0 hpeq hratio hres hrg0x0 hsc1x1 hsf hwr hzd
            · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
              · exact step1one13 badI hDeq hH hSeq hVeq haway0x0 hcf hchg hcr0x0 hdeq hg1c1x0 hg1c1x2 hloss hmcap hmp hpb0x1 hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
              · exact step1one14 badI hDeq hH hSeq hVeq ha haway0x0 hcf hchg hcr0x0 hdeq hep0 hg1c1x0 hg1c1x1 hg1c1x2 hh hloss hmp hpb1x1 hpe1x0 hpeq hratio hrg1x0 hsc1x1 hsf hwr
              · exact step1one15 badI hDeq hH hSeq hVeq haway0x0 hcf hchg hcr0x0 hdeq hep0 hg1c1x0 hg1c1x2 hh hloss hmp hpb2x0 hpb2x1 hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1one16 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step1one17 badI hDeq hH haway0x0 hcf hchg hcr1x0 hcr1x1 hdl hep0 hg1c1x0 hg1c1x1 hg1c1x2 hm hmp ho hpb0x1 hsf hyd
            · exact step1one18 badI hDeq hH haway0x0 hcf hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hmcap hmp ho hpb1x1 hpe1x0 hsf hwr hyd hyy1
            · exact step1one19 badI hDeq hH haway0x0 hcf hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hmcap hmp ho hpb2x1 hpe1x0 hsf hwr hyd hyy1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1one20 badI hDeq hH ha haway0x0 hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · exact step1one21 badI hDeq hH ha haway0x0 hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x2 hh hmcap hpe1x0 hsf hwr hyd hyy1 hzd
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step1one22 badI hDeq hH hP haway0x0 hcf hchgLo hdl hep0 hg1c2x0 hg1c2x2 hloss hm ho hpeq hsc0x1 hsf
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1one23 badI hDeq hH haway0x0 hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hpe0x0 hpeq hsc1x1 hsf hwr hzd
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step1one24 badI hDeq hH haway0x0 hcf hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hmp hpb0x1 hpeq hsc1x1 hsf hwr hzd
            · exact step1one25 badI hDeq hH haway0x0 hcf hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hh hloss hmp hpb1x0 hpb1x1 hpeq hsc1x1 hsf hwr hzd
            · exact step1one26 badI hDeq hH haway0x0 hcf hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hh hloss hmp hpb2x0 hpb2x1 hpeq hsc1x1 hsf hwr hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1one27 badI hDeq hH haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step1one28 badI hDeq hH haway0x0 hcf hchgLo hcr1x0 hdl hep0 hg1c2x0 hg1c2x2 hm hmcap hmp ho hpb0x1 hsf hwr hyd
            · exact step1one29 badI hDeq hH haway0x0 hcf hchgLo hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hmcap hmp ho hpb1x1 hpe1x0 hsf hwr hyd hyy1
            · exact step1one30 badI hDeq hH haway0x0 hcf hchgLo hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hmcap hmp ho hpb2x1 hpe1x0 hsf hwr hyd hyy1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1one31 badI hDeq hH ha haway0x0 hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · exact step1one32 badI hDeq hH ha haway0x0 hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x2 hh hmcap hpe1x0 hsf hwr hyd hyy1 hzd
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step1one33 badI hDeq hP hVeq haway1x0 hcf hchg hdeq hdl hep0 hff hg1c0x0 hg1c0x1 hh hlo hloss hm ho hpeq hratio hres hsc0x1 hsf hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1one34 badI hDeq hH hP hVeq haway1x0 hcf hchg hdeq hep0 hff hg1c0x0 hg1c0x1 hh hlo hm hpe0x1 hratio hres hsf hwp hyy1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step1one35 badI hDeq hP hVeq haway1x0 hcf hchg hdeq hdl hep0 hff hg hg1c0x0 hg1c0x1 hh hlo hmcap hmp hpb0x1 hpe1x0 hratio hres hsf hwr hyy1
          · exact step1one36 badI hDeq hH hP hVeq ha haway1x0 hcf hchg hdeq hep0 hff hg hg1c0x0 hg1c0x1 hh hlo hmp hpb1x1 hpe1x0 hratio hres hsf hwr hyy1
          · exact step1one37 badI hDeq hP hVeq haway1x0 hcf hchg hdeq hdl hep0 hff hg1c0x0 hg1c0x1 hh hlo hmcap hmp hpb2x1 hpe1x0 hratio hres hsf hwp hwr hyy1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step1one38 badI hDeq hP hVeq ha haway1x0 hcf hchg hdeq hff hg1_0 hg1c1x0 hg1c1x2 hh hlo hloss hpeq hratio hres hsc0x1 hsf hyy1
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1one39 badI hDeq hH hVeq haway1x0 hchg hcr0x0 hdeq hep0 hff hg hg1c1x0 hg1c1x2 hh hlo hloss hmcap hpe0x0 hpeq hratio hres hsc1x1 hsf hwr hyy1 hzd
          · rcases hrg with hrg0x0 | hrg1x0
            · exact step1one40 badI hDeq hSeq hVeq ha hchg hcr0x0 hdeq hg1_0 hg1c1x0 hg1c1x2 hlo hloss hpe1x0 hpeq hratio hres hrg0x0 hsc1x1 hsf hwr hzd
            · rcases heven with heven0x0 | heven1x0 | heven2x0
              · exact step1one41 hH heven0x0 hrg1x0
              · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
                · exact step1one42 badI hDeq hH hSeq hVeq hcf hchg hcr0x0 hdeq heven1x0 hg1c1x0 hg1c1x2 hlo hloss hmcap hmp hpb0x1 hpeq hratio hsc1x1 hsf hwr hzd
                · exact step1one43 badI hDeq hSeq hVeq ha hcf hchg hcr0x0 hdeq hep0 heven1x0 hg1_0 hg1c1x0 hg1c1x1 hg1c1x2 hh hlo hloss hmp hpb1x1 hpe1x0 hpeq hratio hsc1x1 hsf hwr
                · exact step1one44 badI hDeq hH hSeq hVeq hcf hchg hcr0x0 hdeq hep0 heven1x0 hg1c1x0 hg1c1x2 hh hlo hloss hmp hpb2x0 hpb2x1 hpeq hratio hsc1x1 hsf hwr hzd
              · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
                · exact step1one45 badI hDeq hH hSeq hVeq hcf hchg hcr0x0 hdeq heven2x0 hg1c1x0 hg1c1x2 hloss hmcap hmp hpb0x1 hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
                · exact step1one46 badI hDeq hH hSeq hVeq ha hcf hchg hcr0x0 hdeq hep0 heven2x0 hg1c1x0 hg1c1x1 hg1c1x2 hh hloss hmp hpb1x1 hpe1x0 hpeq hratio hrg1x0 hsc1x1 hsf hwr
                · exact step1one47 badI hDeq hH hSeq hVeq hcf hchg hcr0x0 hdeq hep0 heven2x0 hg1c1x0 hg1c1x2 hh hloss hmp hpb2x0 hpb2x1 hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1one48 badI hDeq hH hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step1one49 badI hDeq hH hcf hchg hcr1x0 hcr1x1 hdl hep0 hg1c1x0 hg1c1x1 hg1c1x2 hlo hm hmp ho hpb0x1 hsf hyd
            · exact step1one50 badI hDeq hH hcf hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hlo hmcap hmp ho hpb1x1 hpe1x0 hsf hwr hyd hyy1
            · exact step1one51 badI hDeq hH hcf hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hlo hmcap hmp ho hpb2x1 hpe1x0 hsf hwr hyd hyy1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1one52 badI hDeq hH ha hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hlo hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · exact step1one53 badI hDeq hH ha hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x2 hh hlo hmcap hpe1x0 hsf hwr hyd hyy1 hzd
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step1one54 badI hDeq hH hP hcf hchgLo hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hm ho hpeq hsc0x1 hsf
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1one55 badI hDeq hH hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap hpe0x0 hpeq hsc1x1 hsf hwr hzd
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step1one56 badI hDeq hH hcf hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap hmp hpb0x1 hpeq hsc1x1 hsf hwr hzd
            · exact step1one57 badI hDeq hH hcf hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hh hlo hloss hmp hpb1x0 hpb1x1 hpeq hsc1x1 hsf hwr hzd
            · exact step1one58 badI hDeq hH hcf hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hh hlo hloss hmp hpb2x0 hpb2x1 hpeq hsc1x1 hsf hwr hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1one59 badI hDeq hH hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step1one60 badI hDeq hH ha hcf hchgLo hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hlo hm hmcap hmp hpb0x1 hsf hwr hyd hyy1
            · exact step1one61 badI hDeq hH hcf hchgLo hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hlo hmcap hmp ho hpb1x1 hpe1x0 hsf hwr hyd hyy1
            · exact step1one62 badI hDeq hH hcf hchgLo hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hlo hmcap hmp ho hpb2x1 hpe1x0 hsf hwr hyd hyy1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1one63 badI hDeq hH ha hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · exact step1one64 badI hDeq hH ha hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x2 hh hlo hmcap hpe1x0 hsf hwr hyd hyy1 hzd
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · exact step1one65 badI hDeq hH hSeq hVeq haway2x0 hchg hdeq hdl hep0 hg1c0x0 hg1c0x1 hlo hm ho hratio hsf hwp
    · exact step1one66 badI hDeq hH hP hSeq hVeq haway2x0 hcf hchg hdeq hdl hep0 hg1c1x0 hg1c1x2 hlo hm ho hratio hsf
    · exact step1one67 badI hDeq hH hP hSeq hVeq haway2x0 hcf hchgLo hdeq hdl hep0 hg1c2x0 hg1c2x2 hlo hm ho hratio hsf


private theorem step1zero0 {o g1 P wp m zz e2 k loss R fw x ep chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hdl, hep0, hg1c0x0, hg1c0x1, hloss, hm, ho, hpeq, hsc0x1, hsf]

private theorem step1zero1 {a h o g1 wp m yy zz e2 k R x ep chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hm : 0 ≤ m) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, ha, haway0x0, hchg, hdl, hep0, hff, hg1c0x0, hg1c0x1, hh, hm, hpe0x1, hsf, hwp, hyy1]

private theorem step1zero2 {o g g1 P wp m zz e2 k R x ep pb chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hm : 0 ≤ m) (hmp : g - 1 - R - pb ≤ P) (ho : -1 ≤ o) (hpb0x1 : pb = 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hdl, hep0, hg, hg1c0x0, hg1c0x1, hm, hmp, ho, hpb0x1, hsf]

private theorem step1zero3 {a h o g g1 P wp m yy zz e2 th k R x ep pb chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hdl, hep0, hff, hg, hg1c0x0, hg1c0x1, hh, hmcap, hmp, hpb1x1, hpe1x0, hsf, hwr, hyy1]

private theorem step1zero4 {a h o g g1 P wp m yy zz e2 th k R x ep pb chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hdl, hep0, hff, hg, hg1c0x0, hg1c0x1, hh, hmcap, hmp, hpb2x1, hpe1x0, hsf, hwr, hyy1]

private theorem step1zero5 {g1 H : ℤ} (hH : 16 ≤ H) (hg1c1x0 : g1 = H) (hnear0x0 : g1 = 0) : False := by
  linarith only [hH, hg1c1x0, hnear0x0]

private theorem step1zero6 {a o g g1 zd wp zz e2 k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hres : -11 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hVeq, ha, haway0x0, hchg, hcr0x0, hdeq, hg, hg1_0, hg1c1x0, hg1c1x2, hloss, hnear1x0, ho, hpeq, hres, hsc0x1, hsf, hzd]

private theorem step1zero7 {o g1 yd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hm, hnear2x0, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step1zero8 {o g1 P wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear3x0 : H ≤ lg) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, hcf, hchg, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hm, hnear3x0, ho, hpeq, hsc0x1, hsf]

private theorem step1zero9 {o g1 yd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr1x0, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hm, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step1zero10 {o g g1 yd zd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr2x0, hcr2x1, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hm, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step1zero11 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hres : -11 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hVeq, ha, haway0x0, hchg, hcr0x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hnear1x0, hpe0x0, hpeq, hres, hsc1x1, hsf, hwr, hzd]

private theorem step1zero12 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, ha, haway0x0, hchg, hcr0x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hloss, hmcap, hnear2x0, hpe0x1, hpeq, hsc1x1, hsf, hwr, hyd, hyy1, hzd]

private theorem step1zero13 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear3x0 : H ≤ lg) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hchg, hcr0x0, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hnear3x0, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1zero14 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg0x0 : 16 * az ≤ 5 * H) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, ha, haway0x0, hchg, hcr0x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hpe1x0, hpeq, hratio, hrg0x0, hsc1x1, hsf, hwr, hzd]

private theorem step1zero15 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -11 ≤ a + zz + 4 * sc) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, ha, haway0x0, hcf, hchg, hdeq, hg1c1x0, hg1c1x1, hg1c1x2, hloss, hmcap, hmp, hpb0x1, hpe1x0, hpeq, hratio, hres, hrg1x0, hsc1x1, hsf, hwr]

private theorem step1zero16 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1_0 : 0 ≤ g1) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - 1 - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, ha, haway0x0, hcf, hchg, hcr0x0, hdeq, hep0, hg1_0, hg1c1x0, hg1c1x1, hg1c1x2, hh, hloss, hmp, hpb1x1, hpe1x0, hpeq, hratio, hrg1x0, hsc1x1, hsf, hwr]

private theorem step1zero17 {h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - 1 - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h - 1) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, haway0x0, hcf, hchg, hcr0x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hh, hloss, hmp, hpb2x0, hpb2x1, hpeq, hratio, hrg1x0, hsc1x1, hsf, hwr, hzd]

private theorem step1zero18 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (ho : -1 ≤ o) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1zero19 {o g g1 yd zd P wp m zz e2 k R x ep pb chg lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1_0 : 0 ≤ g1) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hm : 0 ≤ m) (hmp : g - 1 - R - pb ≤ P) (ho : -1 ≤ o) (hpb0x1 : pb = 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, haway0x0, hcf, hchg, hcr1x0, hcr1x1, hdl, hep0, hg1_0, hg1c1x1, hg1c1x2, hm, hmp, ho, hpb0x1, hsf, hyd]

private theorem step1zero20 {a h o g g1 yd P wp m yy zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (ho : -1 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hmcap, hmp, ho, hpb1x1, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1zero21 {a h o g g1 yd P wp m yy zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (ho : -1 ≤ o) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hmcap, hmp, ho, hpb2x1, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1zero22 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, haway0x0, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1zero23 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, haway0x0, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hmcap, hpe1x0, hsf, hwr, hyd, hyy1, hzd]

private theorem step1zero24 {o g1 P wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hH, hP, haway0x0, hcf, hchgLo, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hm, ho, hpeq, hsc0x1, hsf]

private theorem step1zero25 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1zero26 {o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb0x1 : pb = 0) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hmp, hpb0x1, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1zero27 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - 1 - R - pb ≤ P) (hpb1x0 : 0 ≤ th - ep - h - 1) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hh, hloss, hmp, hpb1x0, hpb1x1, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1zero28 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - 1 - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h - 1) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hh, hloss, hmp, hpb2x0, hpb2x1, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1zero29 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (ho : -1 ≤ o) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1zero30 {o g g1 yd P wp m zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (ho : -1 ≤ o) (hpb0x1 : pb = 0) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, haway0x0, hcf, hchg, hchgLo, hcr1x0, hdl, hep0, hg1c2x0, hg1c2x2, hm, hmcap, hmp, ho, hpb0x1, hsf, hwr, hyd]

private theorem step1zero31 {a h o g g1 yd P wp m yy zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (ho : -1 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchgLo, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hmcap, hmp, ho, hpb1x1, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1zero32 {a h o g g1 yd P wp m yy zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (ho : -1 ≤ o) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hcf, hchgLo, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hmcap, hmp, ho, hpb2x1, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1zero33 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, haway0x0, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1zero34 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, haway0x0, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hmcap, hpe1x0, hsf, hwr, hyd, hyy1, hzd]

private theorem step1zero35 {a h o g1 zd P wp m yy zz e2 k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -11 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hP, hVeq, haway1x0, hcf, hchg, hdeq, hdl, hep0, hff, hg1c0x0, hg1c0x1, hh, hlo, hloss, hm, ho, hpeq, hratio, hres, hsc0x1, hsf, hyy1]

private theorem step1zero36 {a h o g1 zd P wp m yy zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -11 ≤ a + zz + 4 * sc) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hP, hVeq, haway1x0, hcf, hchg, hdeq, hep0, hff, hg1c0x0, hg1c0x1, hh, hlo, hm, hpe0x1, hratio, hres, hsf, hwp, hyy1]

private theorem step1zero37 {a h o g g1 zd P wp m yy zz e2 th k kr R x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (ho : -1 ≤ o) (hpb0x1 : pb = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -11 ≤ a + zz + 4 * sc) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hVeq, haway1x0, hcf, hchg, hdeq, hdl, hep0, hff, hg1c0x0, hg1c0x1, hh, hlo, hmcap, hmp, ho, hpb0x1, hpe1x0, hratio, hres, hsf, hwp, hwr, hyy1]

private theorem step1zero38 {a h o g g1 zd P wp m yy zz e2 th k kr R x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -11 ≤ a + zz + 4 * sc) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hP, hVeq, haway1x0, hcf, hchg, hdeq, hdl, hep0, hff, hg1c0x0, hg1c0x1, hh, hlo, hmcap, hmp, hpb1x1, hpe1x0, hratio, hres, hsf, hwp, hwr, hyy1]

private theorem step1zero39 {a h o g g1 zd P wp m yy zz e2 th k kr R x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpe1x0 : th - m - 1 - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -11 ≤ a + zz + 4 * sc) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hP, hVeq, haway1x0, hcf, hchg, hdeq, hdl, hep0, hff, hg1c0x0, hg1c0x1, hh, hlo, hmcap, hmp, hpb2x1, hpe1x0, hratio, hres, hsf, hwp, hwr, hyy1]

private theorem step1zero40 {a h o g1 zd P wp m yy zz e2 k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -11 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hP, hVeq, ha, haway1x0, hcf, hchg, hdeq, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hlo, hloss, hm, hpeq, hratio, hres, hsc0x1, hsf, hyy1]

private theorem step1zero41 {a h o g g1 zd wp m yy zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -11 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hVeq, haway1x0, hchg, hcr0x0, hdeq, hdl, hep0, hff, hg, hg1c1x0, hg1c1x2, hh, hlo, hloss, hmcap, hpe0x0, hpeq, hratio, hres, hsc1x1, hsf, hwr, hyy1, hzd]

private theorem step1zero42 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg0x0 : 16 * az ≤ 5 * H) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, ha, hchg, hcr0x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hlo, hloss, hmcap, hpe1x0, hpeq, hratio, hrg0x0, hsc1x1, hsf, hwr, hzd]

private theorem step1zero43 {H az : ℤ} (hH : 16 ≤ H) (heven0x0 : 16 * az ≤ 5 * H) (hrg1x0 : 6 * H ≤ 16 * az) : False := by
  linarith only [hH, heven0x0, hrg1x0]

private theorem step1zero44 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (heven1x0 : 7 * H ≤ 16 * az) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -11 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, hcf, hchg, hcr0x0, hdeq, heven1x0, hg1c1x0, hg1c1x2, hlo, hloss, hmcap, hmp, hpb0x1, hpe1x0, hpeq, hratio, hres, hsc1x1, hsf, hwr, hzd]

private theorem step1zero45 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (heven2x0 : 0 ≤ lg) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -11 ≤ a + zz + 4 * sc) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, ha, hcf, hchg, hdeq, heven2x0, hg1c1x0, hg1c1x1, hg1c1x2, hloss, hmcap, hmp, hpb0x1, hpe1x0, hpeq, hratio, hres, hrg1x0, hsc1x1, hsf, hwr]

private theorem step1zero46 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (heven1x0 : 7 * H ≤ 16 * az) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmp : g - 1 - R - pb ≤ P) (hpb1x0 : 0 ≤ th - ep - h - 1) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -11 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, hcf, hchg, hcr0x0, hdeq, hep0, heven1x0, hg1c1x0, hg1c1x2, hh, hlo, hloss, hmp, hpb1x0, hpb1x1, hpe1x0, hpeq, hratio, hres, hsc1x1, hsf, hwr, hzd]

private theorem step1zero47 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (heven2x0 : 0 ≤ lg) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - 1 - R - pb ≤ P) (hpb1x0 : 0 ≤ th - ep - h - 1) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -11 ≤ a + zz + 4 * sc) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, hcf, hchg, hcr0x0, hdeq, hep0, heven2x0, hg1c1x0, hg1c1x2, hh, hloss, hmp, hpb1x0, hpb1x1, hpe1x0, hpeq, hratio, hres, hrg1x0, hsc1x1, hsf, hwr, hzd]

private theorem step1zero48 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (heven1x0 : 7 * H ≤ 16 * az) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmp : g - 1 - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h - 1) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -11 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, hcf, hchg, hcr0x0, hdeq, hep0, heven1x0, hg1c1x0, hg1c1x2, hh, hlo, hloss, hmp, hpb2x0, hpb2x1, hpe1x0, hpeq, hratio, hres, hsc1x1, hsf, hwr, hzd]

private theorem step1zero49 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (heven2x0 : 0 ≤ lg) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - 1 - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h - 1) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -11 ≤ a + zz + 4 * sc) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, hcf, hchg, hcr0x0, hdeq, hep0, heven2x0, hg1c1x0, hg1c1x2, hh, hloss, hmp, hpb2x0, hpb2x1, hpe1x0, hpeq, hratio, hres, hrg1x0, hsc1x1, hsf, hwr, hzd]

private theorem step1zero50 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (ho : -1 ≤ o) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1zero51 {o g g1 yd zd P wp m zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (ho : -1 ≤ o) (hpb0x1 : pb = 0) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hcf, hchg, hcr1x0, hcr1x1, hdl, hep0, hg1c1x0, hg1c1x1, hg1c1x2, hlo, hm, hmcap, hmp, ho, hpb0x1, hsf, hwr, hyd]

private theorem step1zero52 {a h o g g1 yd P wp m yy zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (ho : -1 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hlo, hmcap, hmp, ho, hpb1x1, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1zero53 {a h o g g1 yd P wp m yy zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (ho : -1 ≤ o) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hlo, hmcap, hmp, ho, hpb2x1, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1zero54 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hlo, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1zero55 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hlo, hmcap, hpe1x0, hsf, hwr, hyd, hyy1, hzd]

private theorem step1zero56 {o g1 P wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hH, hP, hcf, hchgLo, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hm, ho, hpeq, hsc0x1, hsf]

private theorem step1zero57 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1zero58 {o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb0x1 : pb = 0) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hcf, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, hmp, hpb0x1, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1zero59 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmp : g - 1 - R - pb ≤ P) (hpb1x0 : 0 ≤ th - ep - h - 1) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hcf, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hh, hlo, hloss, hmp, hpb1x0, hpb1x1, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1zero60 {h o g g1 zd P wp m zz e2 th k loss R fw x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmp : g - 1 - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h - 1) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hcf, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hh, hlo, hloss, hmp, hpb2x0, hpb2x1, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step1zero61 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (ho : -1 ≤ o) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1zero62 {o g g1 yd P wp m zz e2 k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg : 0 ≤ g) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (hmp : g - 1 - R - pb ≤ P) (ho : -1 ≤ o) (hpb0x1 : pb = 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hcf, hchgLo, hcr1x0, hdl, hep0, hg, hg1c2x0, hg1c2x2, hlo, hm, hmp, ho, hpb0x1, hsf, hyd]

private theorem step1zero63 {a h o g g1 yd P wp m yy zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (ho : -1 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hcf, hchgLo, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hlo, hmcap, hmp, ho, hpb1x1, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1zero64 {a h o g g1 yd P wp m yy zz e2 th k R x ep pb chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (ho : -1 ≤ o) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hcf, hchgLo, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hlo, hmcap, hmp, ho, hpb2x1, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step1zero65 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step1zero66 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hlo, hmcap, hpe1x0, hsf, hwr, hyd, hyy1, hzd]

private theorem step1zero67 {o g1 zd wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (ho : -1 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway2x0, hchg, hdeq, hdl, hep0, hg1c0x0, hg1c0x1, hlo, hm, ho, hratio, hsf, hwp]

private theorem step1zero68 {o g1 zd P wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (ho : -1 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hH, hP, hSeq, hVeq, haway2x0, hcf, hchg, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hlo, hm, ho, hratio, hsf]

private theorem step1zero69 {o g1 zd P wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (ho : -1 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hH, hP, hSeq, hVeq, haway2x0, hcf, hchgLo, hdeq, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hm, ho, hratio, hsf]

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
    (hres : -11 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az)
    (lg : ℤ) (hlo : -H ≤ 4 * lg)
    (heven : 16 * az ≤ 5 * H ∨ 7 * H ≤ 16 * az ∨ 0 ≤ lg)
    (haway : 0 ≤ lg ∨ H ≤ 4 * (4 * az - zd) ∨ 4 * (4 * az - zd) ≤ -H)
    (hnear : g1 = 0 ∨ 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H ∨ 4 * (g1 + yd - wp) ≤ 3 * H ∨ H ≤ lg) :
    10000 * (g1 - R) ≤ 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) := by
  by_contra! bad
  have badI : 2209 * k + 29561 * x + 9011 * zz + 1461 * chg + (47443) + 174 * (lg - g1) + 1 ≤ 10000 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; omega
  rcases haway with haway0x0 | haway1x0 | haway2x0
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step1zero0 badI hDeq hP haway0x0 hcf hchg hdl hep0 hg1c0x0 hg1c0x1 hloss hm ho hpeq hsc0x1 hsf
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1zero1 badI hDeq ha haway0x0 hchg hdl hep0 hff hg1c0x0 hg1c0x1 hh hm hpe0x1 hsf hwp hyy1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step1zero2 badI hDeq hP haway0x0 hcf hchg hdl hep0 hg hg1c0x0 hg1c0x1 hm hmp ho hpb0x1 hsf
          · exact step1zero3 badI hDeq hP haway0x0 hcf hchg hdl hep0 hff hg hg1c0x0 hg1c0x1 hh hmcap hmp hpb1x1 hpe1x0 hsf hwr hyy1
          · exact step1zero4 badI hDeq hP haway0x0 hcf hchg hdl hep0 hff hg hg1c0x0 hg1c0x1 hh hmcap hmp hpb2x1 hpe1x0 hsf hwr hyy1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
          · exact step1zero5 hH hg1c1x0 hnear0x0
          · exact step1zero6 badI hDeq hVeq ha haway0x0 hchg hcr0x0 hdeq hg hg1_0 hg1c1x0 hg1c1x2 hloss hnear1x0 ho hpeq hres hsc0x1 hsf hzd
          · exact step1zero7 badI hDeq hH haway0x0 hchg hdl hep0 hg1c1x0 hg1c1x2 hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
          · exact step1zero8 badI hDeq hP hcf hchg hdl hep0 hg1c1x0 hg1c1x2 hloss hm hnear3x0 ho hpeq hsc0x1 hsf
        · exact step1zero9 badI hDeq hH haway0x0 hchg hcr1x0 hdl hep0 hg1c1x0 hg1c1x2 hloss hm ho hpeq hsc0x1 hsf hyd
        · exact step1zero10 badI hDeq hH haway0x0 hchg hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hloss hm ho hpeq hsc0x1 hsf hyd
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
            · exact step1zero5 hH hg1c1x0 hnear0x0
            · exact step1zero11 badI hDeq hVeq ha haway0x0 hchg hcr0x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hnear1x0 hpe0x0 hpeq hres hsc1x1 hsf hwr hzd
            · exact step1zero12 badI hDeq ha haway0x0 hchg hcr0x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hloss hmcap hnear2x0 hpe0x1 hpeq hsc1x1 hsf hwr hyd hyy1 hzd
            · exact step1zero13 badI hDeq hchg hcr0x0 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hnear3x0 hpe0x0 hpeq hsc1x1 hsf hwr hzd
          · rcases hrg with hrg0x0 | hrg1x0
            · exact step1zero14 badI hDeq hSeq hVeq ha haway0x0 hchg hcr0x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hpe1x0 hpeq hratio hrg0x0 hsc1x1 hsf hwr hzd
            · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
              · exact step1zero15 badI hDeq hSeq hVeq ha haway0x0 hcf hchg hdeq hg1c1x0 hg1c1x1 hg1c1x2 hloss hmcap hmp hpb0x1 hpe1x0 hpeq hratio hres hrg1x0 hsc1x1 hsf hwr
              · exact step1zero16 badI hDeq hSeq hVeq ha haway0x0 hcf hchg hcr0x0 hdeq hep0 hg1_0 hg1c1x0 hg1c1x1 hg1c1x2 hh hloss hmp hpb1x1 hpe1x0 hpeq hratio hrg1x0 hsc1x1 hsf hwr
              · exact step1zero17 badI hDeq hSeq hVeq haway0x0 hcf hchg hcr0x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hh hloss hmp hpb2x0 hpb2x1 hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1zero18 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step1zero19 badI hDeq haway0x0 hcf hchg hcr1x0 hcr1x1 hdl hep0 hg1_0 hg1c1x1 hg1c1x2 hm hmp ho hpb0x1 hsf hyd
            · exact step1zero20 badI hDeq hH haway0x0 hcf hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hmcap hmp ho hpb1x1 hpe1x0 hsf hwr hyd hyy1
            · exact step1zero21 badI hDeq hH haway0x0 hcf hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hmcap hmp ho hpb2x1 hpe1x0 hsf hwr hyd hyy1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1zero22 badI hDeq hH ha haway0x0 hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · exact step1zero23 badI hDeq hH ha haway0x0 hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x2 hh hmcap hpe1x0 hsf hwr hyd hyy1 hzd
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step1zero24 badI hDeq hH hP haway0x0 hcf hchgLo hdl hep0 hg1c2x0 hg1c2x2 hloss hm ho hpeq hsc0x1 hsf
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1zero25 badI hDeq hH haway0x0 hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hpe0x0 hpeq hsc1x1 hsf hwr hzd
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step1zero26 badI hDeq hH haway0x0 hcf hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hmp hpb0x1 hpeq hsc1x1 hsf hwr hzd
            · exact step1zero27 badI hDeq hH haway0x0 hcf hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hh hloss hmp hpb1x0 hpb1x1 hpeq hsc1x1 hsf hwr hzd
            · exact step1zero28 badI hDeq hH haway0x0 hcf hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hh hloss hmp hpb2x0 hpb2x1 hpeq hsc1x1 hsf hwr hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1zero29 badI hDeq hH haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step1zero30 badI hDeq haway0x0 hcf hchg hchgLo hcr1x0 hdl hep0 hg1c2x0 hg1c2x2 hm hmcap hmp ho hpb0x1 hsf hwr hyd
            · exact step1zero31 badI hDeq hH haway0x0 hcf hchgLo hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hmcap hmp ho hpb1x1 hpe1x0 hsf hwr hyd hyy1
            · exact step1zero32 badI hDeq hH haway0x0 hcf hchgLo hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hmcap hmp ho hpb2x1 hpe1x0 hsf hwr hyd hyy1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1zero33 badI hDeq hH ha haway0x0 hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · exact step1zero34 badI hDeq hH ha haway0x0 hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x2 hh hmcap hpe1x0 hsf hwr hyd hyy1 hzd
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step1zero35 badI hDeq hP hVeq haway1x0 hcf hchg hdeq hdl hep0 hff hg1c0x0 hg1c0x1 hh hlo hloss hm ho hpeq hratio hres hsc0x1 hsf hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step1zero36 badI hDeq hH hP hVeq haway1x0 hcf hchg hdeq hep0 hff hg1c0x0 hg1c0x1 hh hlo hm hpe0x1 hratio hres hsf hwp hyy1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step1zero37 badI hDeq hVeq haway1x0 hcf hchg hdeq hdl hep0 hff hg1c0x0 hg1c0x1 hh hlo hmcap hmp ho hpb0x1 hpe1x0 hratio hres hsf hwp hwr hyy1
          · exact step1zero38 badI hDeq hP hVeq haway1x0 hcf hchg hdeq hdl hep0 hff hg1c0x0 hg1c0x1 hh hlo hmcap hmp hpb1x1 hpe1x0 hratio hres hsf hwp hwr hyy1
          · exact step1zero39 badI hDeq hP hVeq haway1x0 hcf hchg hdeq hdl hep0 hff hg1c0x0 hg1c0x1 hh hlo hmcap hmp hpb2x1 hpe1x0 hratio hres hsf hwp hwr hyy1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step1zero40 badI hDeq hP hVeq ha haway1x0 hcf hchg hdeq hdl hep0 hff hg1c1x0 hg1c1x2 hh hlo hloss hm hpeq hratio hres hsc0x1 hsf hyy1
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1zero41 badI hDeq hVeq haway1x0 hchg hcr0x0 hdeq hdl hep0 hff hg hg1c1x0 hg1c1x2 hh hlo hloss hmcap hpe0x0 hpeq hratio hres hsc1x1 hsf hwr hyy1 hzd
          · rcases hrg with hrg0x0 | hrg1x0
            · exact step1zero42 badI hDeq hSeq hVeq ha hchg hcr0x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hlo hloss hmcap hpe1x0 hpeq hratio hrg0x0 hsc1x1 hsf hwr hzd
            · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
              · rcases heven with heven0x0 | heven1x0 | heven2x0
                · exact step1zero43 hH heven0x0 hrg1x0
                · exact step1zero44 badI hDeq hSeq hVeq hcf hchg hcr0x0 hdeq heven1x0 hg1c1x0 hg1c1x2 hlo hloss hmcap hmp hpb0x1 hpe1x0 hpeq hratio hres hsc1x1 hsf hwr hzd
                · exact step1zero45 badI hDeq hSeq hVeq ha hcf hchg hdeq heven2x0 hg1c1x0 hg1c1x1 hg1c1x2 hloss hmcap hmp hpb0x1 hpe1x0 hpeq hratio hres hrg1x0 hsc1x1 hsf hwr
              · rcases heven with heven0x0 | heven1x0 | heven2x0
                · exact step1zero43 hH heven0x0 hrg1x0
                · exact step1zero46 badI hDeq hSeq hVeq hcf hchg hcr0x0 hdeq hep0 heven1x0 hg1c1x0 hg1c1x2 hh hlo hloss hmp hpb1x0 hpb1x1 hpe1x0 hpeq hratio hres hsc1x1 hsf hwr hzd
                · exact step1zero47 badI hDeq hSeq hVeq hcf hchg hcr0x0 hdeq hep0 heven2x0 hg1c1x0 hg1c1x2 hh hloss hmp hpb1x0 hpb1x1 hpe1x0 hpeq hratio hres hrg1x0 hsc1x1 hsf hwr hzd
              · rcases heven with heven0x0 | heven1x0 | heven2x0
                · exact step1zero43 hH heven0x0 hrg1x0
                · exact step1zero48 badI hDeq hSeq hVeq hcf hchg hcr0x0 hdeq hep0 heven1x0 hg1c1x0 hg1c1x2 hh hlo hloss hmp hpb2x0 hpb2x1 hpe1x0 hpeq hratio hres hsc1x1 hsf hwr hzd
                · exact step1zero49 badI hDeq hSeq hVeq hcf hchg hcr0x0 hdeq hep0 heven2x0 hg1c1x0 hg1c1x2 hh hloss hmp hpb2x0 hpb2x1 hpe1x0 hpeq hratio hres hrg1x0 hsc1x1 hsf hwr hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1zero50 badI hDeq hH hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step1zero51 badI hDeq hcf hchg hcr1x0 hcr1x1 hdl hep0 hg1c1x0 hg1c1x1 hg1c1x2 hlo hm hmcap hmp ho hpb0x1 hsf hwr hyd
            · exact step1zero52 badI hDeq hH hcf hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hlo hmcap hmp ho hpb1x1 hpe1x0 hsf hwr hyd hyy1
            · exact step1zero53 badI hDeq hH hcf hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hlo hmcap hmp ho hpb2x1 hpe1x0 hsf hwr hyd hyy1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1zero54 badI hDeq hH ha hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hlo hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · exact step1zero55 badI hDeq hH ha hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x2 hh hlo hmcap hpe1x0 hsf hwr hyd hyy1 hzd
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step1zero56 badI hDeq hH hP hcf hchgLo hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hm ho hpeq hsc0x1 hsf
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1zero57 badI hDeq hH hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap hpe0x0 hpeq hsc1x1 hsf hwr hzd
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step1zero58 badI hDeq hH hcf hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap hmp hpb0x1 hpeq hsc1x1 hsf hwr hzd
            · exact step1zero59 badI hDeq hH hcf hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hh hlo hloss hmp hpb1x0 hpb1x1 hpeq hsc1x1 hsf hwr hzd
            · exact step1zero60 badI hDeq hH hcf hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hh hlo hloss hmp hpb2x0 hpb2x1 hpeq hsc1x1 hsf hwr hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1zero61 badI hDeq hH hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step1zero62 badI hDeq hH hcf hchgLo hcr1x0 hdl hep0 hg hg1c2x0 hg1c2x2 hlo hm hmp ho hpb0x1 hsf hyd
            · exact step1zero63 badI hDeq hH hcf hchgLo hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hlo hmcap hmp ho hpb1x1 hpe1x0 hsf hwr hyd hyy1
            · exact step1zero64 badI hDeq hH hcf hchgLo hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hlo hmcap hmp ho hpb2x1 hpe1x0 hsf hwr hyd hyy1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step1zero65 badI hDeq hH ha hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · exact step1zero66 badI hDeq hH ha hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x2 hh hlo hmcap hpe1x0 hsf hwr hyd hyy1 hzd
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · exact step1zero67 badI hDeq hH hSeq hVeq haway2x0 hchg hdeq hdl hep0 hg1c0x0 hg1c0x1 hlo hm ho hratio hsf hwp
    · exact step1zero68 badI hDeq hH hP hSeq hVeq haway2x0 hcf hchg hdeq hdl hep0 hg1c1x0 hg1c1x2 hlo hm ho hratio hsf
    · exact step1zero69 badI hDeq hH hP hSeq hVeq haway2x0 hcf hchgLo hdeq hdl hep0 hg1c2x0 hg1c2x2 hlo hm ho hratio hsf

theorem TerminalPointRows.powerStep6416_2 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (az orderH charge : ℤ) (hH : 16 ≤ orderH)
    (ratioOrder : 4 * az = n.secondDenominator + 4 * n.terminalDenominator +
      3 * n.terminalVOrder - n.resultantDirection - n.finalSource)
    (chargeNonnegative : 0 ≤ charge) (chargeLower : n.secondNumerator - orderH ≤ charge)
    (g1ZeroOrH : n.secondNumerator ≤ 0 ∨ orderH ≤ n.secondNumerator)
    (g1HOr2H : n.secondNumerator ≤ orderH ∨ 2 * orderH ≤ n.secondNumerator)
    (ratioGap : 16 * az ≤ 5 * orderH ∨ 6 * orderH ≤ 16 * az)
    (lg : ℤ) (hlo : -orderH ≤ 4 * lg)
    (heven : 16 * az ≤ 5 * orderH ∨ 7 * orderH ≤ 16 * az ∨ 0 ≤ lg)
    (haway : 0 ≤ lg ∨ orderH ≤ 4 * (4 * az - n.secondDenominator) ∨ 4 * (4 * az - n.secondDenominator) ≤ -orderH)
    (hnear : n.secondNumerator = 0 ∨ 4 * n.logFirst ≤ 3 * orderH ∨ 4 * n.logSecond ≤ 3 * orderH ∨ orderH ≤ lg) :
    10000 * (n.secondNumerator - n.firstDirection) ≤
      2209 * n.determinant + 29561 * n.terminalDenominator + 9011 * n.finalSource + 1461 * charge + k.lossPowerBonus6416_2 + 174 * (lg - n.secondNumerator) := by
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossPowerBonus6416_2, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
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
       charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_ext rfl) ratioGap lg hlo heven haway hnear
    linarith only [hgoal]
  | high =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossPowerBonus6416_2, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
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
      (by have := data.high_resultant rfl (Or.inl rfl); omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap lg hlo heven haway hnear
    linarith only [hgoal]
  | exception =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossPowerBonus6416_2, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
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
      (by have := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap lg hlo heven haway hnear
    linarith only [hgoal]
  | three =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossPowerBonus6416_2, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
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
      (by have := data.three_resultant rfl; omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap lg hlo heven haway hnear
    linarith only [hgoal]
  | one =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossPowerBonus6416_2, mul_one] at hsc hpe hpb ⊢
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
      (by have := data.one_resultant rfl; omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap lg hlo heven haway hnear
    linarith only [hgoal]
  | zero =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossPowerBonus6416_2, mul_one] at hsc hpe hpb ⊢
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
      (by have := data.zero_resultant rfl; omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap lg hlo heven haway hnear
    linarith only [hgoal]

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index

noncomputable def terminalLossPowerBonus6416_2 (D : KerD45Data) (x : L) : ℤ :=
  -20515 * alphaThreeCredit D x + 20685 * terminalSiteCredit (fun i => D.k i = 1) x +
    47443 * terminalSiteCredit (fun i => D.k i = 0) x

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

theorem terminalLossPowerBonus6416_2_sum (D : KerD45Data) (cap : ∀ i, D.k i ≤ 3) (s : Finset L)
    (ht : alphaThreeSites D ⊆ s)
    (ho : terminalMarkedSites (fun i => D.k i = 1) ⊆ s)
    (hz : terminalMarkedSites (fun i => D.k i = 0) ⊆ s) :
    (∑ x ∈ s, terminalLossPowerBonus6416_2 D x) =
      -20515 * (D.n3 : ℤ) + 20685 * (D.n1 : ℤ) + 47443 * (D.n0 : ℤ) := by
  unfold terminalLossPowerBonus6416_2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_three_credit D cap s ht, sum_terminalSiteCredit _ _ ho, sum_terminalSiteCredit _ _ hz,
    one_card_lossI, zero_card_lossI]

theorem site_lossPowerBonus6416_2 {D : KerD45Data} {z : L} {k : TerminalSiteKind}
    (atSite : TerminalSiteAt D z k) :
    k.lossPowerBonus6416_2 = terminalLossPowerBonus6416_2 D z := by
  have t := atSite.site_values.2.2
  unfold terminalLossPowerBonus6416_2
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

