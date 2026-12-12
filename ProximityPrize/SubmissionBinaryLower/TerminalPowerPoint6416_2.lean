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
  | .three => -43
  | .one => 23
  | .zero => 42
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

private theorem step2exterior0 {o g1 P wp m zz e2 k loss R fw x ep chg lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hdl, hep0, hg1c0x0, hg1c0x1, hloss, hm, ho, hpeq, hsc0x1, hsf]

private theorem step2exterior1 {o g1 P wp m zz e2 k loss R fw x ep chg lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  omega

private theorem step2exterior2 {g1 H : ℤ} (hH : 16 ≤ H) (hg1c2x0 : g1 = H) (hnear0x0 : g1 = 0) : False := by
  linarith only [hH, hg1c2x0, hnear0x0]

private theorem step2exterior3 {a o g1 zd wp m zz e2 k kr loss R fw x Vv sc ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway0x0, hchg, hdeq, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hm, hnear1x0, hpeq, hsc0x1, hsf, hzd]

private theorem step2exterior4 {o g1 yd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hm, hnear2x0, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step2exterior5 {o g1 P wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear3x0 : H ≤ lg) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, hcf, hchg, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hm, hnear3x0, ho, hpeq, hsc0x1, hsf]

private theorem step2exterior6 {g1 H : ℤ} (hH : 16 ≤ H) (hg1c3x0 : 2 * H ≤ g1) (hnear0x0 : g1 = 0) : False := by
  linarith only [hH, hg1c3x0, hnear0x0]

private theorem step2exterior7 {a o g1 zd wp m zz e2 k kr loss R fw x Vv sc ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway0x0, hchgLo, hdeq, hdl, hep0, hg1c3x0, hg1c3x2, hloss, hm, hnear1x0, hpeq, hsc0x1, hsf, hzd]

private theorem step2exterior8 {o g1 yd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hdl, hep0, hg1c3x0, hg1c3x2, hloss, hm, hnear2x0, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step2exterior9 {o g1 P wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear3x0 : H ≤ lg) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, hcf, hchgLo, hdl, hep0, hg1c3x2, hloss, hm, hnear3x0, ho, hpeq, hsc0x1, hsf]

private theorem step2exterior10 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hcr0x0, hdl, hep0, hg1c0x0, hg1c0x1, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step2exterior11 {o g1 P wp m zz e2 th k loss R fw x ep chg lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hdl, hep0, hg1c0x0, hg1c0x1, hloss, hmcap, ho, hpe0x0, hpeq, hsc1x1, hsf]

private theorem step2exterior12 {a h o g g1 yd wp m yy zz e2 th k loss R fw x ep chg lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1_0 : 0 ≤ g1) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step2exterior13 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hcr2x1, hdl, hep0, hg1c0x0, hg1c0x1, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step2exterior14 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step2exterior15 {o g1 P wp m zz e2 th k loss R fw x ep chg lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x0 : th ≤ 2 * m) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) : False := by
  omega

private theorem step2exterior16 {a h o g g1 P wp m yy zz e2 th k R x ep chg lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hh : 0 ≤ h) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step2exterior17 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step2exterior18 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway0x0, hchg, hcr0x0, hdeq, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hnear1x0, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step2exterior19 {a o g g1 zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, haway0x0, hchg, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hpe1x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step2exterior20 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : g1 = H) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step2exterior21 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : g1 = H) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step2exterior22 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr2x0, hcr2x1, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step2exterior23 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x1, hg1c2x2, hloss, hnear2x0, ho, hpe0x0, hpeq, hsc1x1, hsf, hwr, hyd]

private theorem step2exterior24 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear3x0 : H ≤ lg) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hP, hcf, hchg, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hnear3x0, ho, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step2exterior25 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway0x0, hchgLo, hcr0x0, hdeq, hdl, hep0, hg1c3x0, hg1c3x2, hloss, hmcap, hnear1x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step2exterior26 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x1 : zd = 0) (hg1c3x2 : zz = 0) (hh : 0 ≤ h) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c3x0, hg1c3x1, hg1c3x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step2exterior27 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x1 : zd = 0) (hg1c3x2 : zz = 0) (hh : 0 ≤ h) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c3x0, hg1c3x1, hg1c3x2, hh, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step2exterior28 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hg1c3x0, hg1c3x2, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step2exterior29 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hcr0x0, hdl, hep0, hg1c3x0, hg1c3x2, hloss, hmcap, hnear2x0, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step2exterior30 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear3x0 : H ≤ lg) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hP, hcf, hchgLo, hcr0x0, hdl, hep0, hg1c3x2, hloss, hmcap, hnear3x0, ho, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step2exterior31 {o g1 zd wp zz e2 k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, haway1x0, hchg, hdeq, hg1c0x0, hg1c0x1, hlo, hloss, ho, hpeq, hratio, hsc0x1, hsf, hwp]

private theorem step2exterior32 {a h o g g1 zd wp m yy zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x1 : ep ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, haway1x0, hchg, hcr0x0, hdeq, hep0, hff, hg, hg1c0x0, hg1c0x1, hh, hlo, hloss, hmcap, hpe0x1, hpeq, hratio, hsc1x1, hsf, hwr, hyy1, hzd]

private theorem step2exterior33 {a h o g g1 zd wp m yy zz e2 th k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step2exterior34 {a h o g1 zd wp m yy zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpe0x1 : ep ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step2exterior35 {o g g1 zd P wp zz e2 k kr R x Vv sc pb chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hlo : -H ≤ 4 * lg) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb0x1 : pb = 0) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, haway1x0, hcf, hchg, hdeq, hg, hg1c0x0, hg1c0x1, hlo, hmp, ho, hpb0x1, hratio, hsf, hwp]

private theorem step2exterior36 {h o g g1 zd P wp m zz e2 th k kr R x Vv sc ep pb chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, haway1x0, hcf, hchg, hdeq, hep0, hg1c0x0, hg1c0x1, hh, hlo, hm, hmp, ho, hpb1x1, hratio, hsf, hwp, hwr]

private theorem step2exterior37 {a h o g g1 yd zd P wp m yy zz e2 th k kr R x Vv sc ep pb chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step2exterior38 {a h o g g1 zd wp m yy zz e2 th k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hcr2x1 : g + zd ≤ wp) (hdeq : k = 2 * kr) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step2exterior39 {o g1 zd P wp zz e2 k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  omega

private theorem step2exterior40 {a h o g g1 zd P wp m yy zz e2 th k kr R x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hpe0x0 : ep ≤ th - m) (hpe0x1 : ep ≤ a + 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step2exterior41 {o g g1 zd P wp zz e2 k kr R x Vv sc pb chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hg : 0 ≤ g) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hlo : -H ≤ 4 * lg) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb0x1 : pb = 0) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, hSeq, hVeq, haway1x0, hcf, hchg, hdeq, hg, hg1c1x0, hg1c1x1, hlo, hmp, ho, hpb0x1, hratio, hsf]

private theorem step2exterior42 {h o g g1 zd P wp m zz e2 th k kr R x Vv sc ep pb chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hP, hSeq, hVeq, haway1x0, hcf, hchg, hdeq, hep0, hg1c1x0, hg1c1x1, hh, hlo, hm, hmp, ho, hpb1x1, hratio, hsf, hwr]

private theorem step2exterior43 {h o g g1 zd P wp m zz e2 th k kr R x Vv sc ep pb chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb2x0 : 0 ≤ th - ep - h) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  omega

private theorem step2exterior44 {a o g1 zd wp m zz e2 k kr loss R fw x Vv sc ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hm, hnear1x0, hpeq, hsc0x1, hsf, hzd]

private theorem step2exterior45 {o g1 yd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hchg, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hm, hnear2x0, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step2exterior46 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hchg, hcr0x0, hdeq, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hnear1x0, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step2exterior47 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg0x0 : 16 * az ≤ 5 * H) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hchg, hcr0x0, hdeq, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hpe1x0, hpeq, hratio, hrg0x0, hsc1x1, hsf, hwr, hzd]

private theorem step2exterior48 {o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, hchg, hcr0x0, hdeq, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, hpeq, hratio, hrg1x0, hsc1x1, hsf, hwr, hzd]

private theorem step2exterior49 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : g1 = H) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step2exterior50 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : g1 = H) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step2exterior51 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr2x0, hcr2x1, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step2exterior52 {o g g1 yd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg : 0 ≤ g) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hchg, hdl, hep0, hg, hg1c2x0, hg1c2x2, hlo, hloss, hnear2x0, ho, hpe0x0, hpeq, hsc1x1, hsf, hwr, hyd]

private theorem step2exterior53 {a o g1 zd wp m zz e2 k kr loss R fw x Vv sc ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hchgLo : g1 - H ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1c3x0, hg1c3x2, hlo, hloss, hm, hnear1x0, hpeq, hsc0x1, hsf, hzd]

private theorem step2exterior54 {o g1 yd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hdl, hep0, hg1c3x0, hg1c3x2, hlo, hloss, hm, hnear2x0, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step2exterior55 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr0x0, hdeq, hdl, hep0, hg1c3x0, hg1c3x2, hlo, hloss, hmcap, hnear1x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step2exterior56 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x1 : zd = 0) (hg1c3x2 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c3x0, hg1c3x1, hg1c3x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step2exterior57 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x1 : zd = 0) (hg1c3x2 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c3x0, hg1c3x1, hg1c3x2, hh, hlo, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step2exterior58 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hg1c3x0, hg1c3x2, hlo, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step2exterior59 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr0x0, hdl, hep0, hg1c3x0, hg1c3x2, hlo, hloss, hmcap, hnear2x0, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step2exterior60 {o g1 zd wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (ho : 0 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway2x0, hchg, hdeq, hdl, hep0, hg1c0x0, hg1c0x1, hlo, hm, ho, hratio, hsf, hwp]

private theorem step2exterior61 {o g1 zd P wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (ho : 0 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hH, hP, hSeq, hVeq, haway2x0, hcf, hchg, hdeq, hdl, hep0, hg1c1x0, hg1c1x1, hlo, hm, ho, hratio, hsf]

private theorem step2exterior62 {a g1 zd m zz k kr R x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hH, hSeq, hVeq, ha, haway2x0, hchg, hdeq, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hm, hnear1x0, hratio, hzd]

private theorem step2exterior63 {o g1 yd zd wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : 0 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway2x0, hchg, hdeq, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hm, hnear2x0, ho, hratio, hsf, hyd]

private theorem step2exterior64 {o g1 zd wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hm : 0 ≤ m) (hnear3x0 : H ≤ lg) (ho : 0 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway2x0, hchg, hdeq, hdl, hep0, hg1c2x0, hg1c2x2, hm, hnear3x0, ho, hratio, hsf, hwp]

private theorem step2exterior65 {o g1 yd zd wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (ho : 0 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway2x0, hchg, hcr1x0, hdeq, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hm, ho, hratio, hsf, hyd]

private theorem step2exterior66 {o g g1 yd zd wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (ho : 0 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway2x0, hchg, hcr2x0, hcr2x1, hdeq, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hm, ho, hratio, hsf, hyd]

private theorem step2exterior67 {a g1 zd m zz k kr R x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchgLo : g1 - H ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hH, hSeq, hVeq, ha, haway2x0, hchgLo, hdeq, hdl, hep0, hg1c3x0, hg1c3x2, hlo, hm, hnear1x0, hratio, hzd]

private theorem step2exterior68 {o g1 yd zd wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchgLo : g1 - H ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : 0 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway2x0, hchgLo, hdeq, hdl, hep0, hg1c3x0, hg1c3x2, hlo, hm, hnear2x0, ho, hratio, hsf, hyd]

private theorem step2exterior69 {o g1 zd wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchgLo : g1 - H ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x2 : zz = 0) (hm : 0 ≤ m) (hnear3x0 : H ≤ lg) (ho : 0 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway2x0, hchgLo, hdeq, hdl, hep0, hg1c3x2, hm, hnear3x0, ho, hratio, hsf, hwp]

private theorem step2exterior70 {o g1 yd zd wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (ho : 0 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway2x0, hchgLo, hcr1x0, hdeq, hdl, hep0, hg1c3x0, hg1c3x2, hlo, hm, ho, hratio, hsf, hyd]

private theorem step2exterior71 {o g g1 yd zd wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (ho : 0 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway2x0, hchgLo, hcr2x0, hcr2x1, hdeq, hdl, hep0, hg1c3x0, hg1c3x2, hlo, hm, ho, hratio, hsf, hyd]

private theorem leaf2_exterior_int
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
    10 * (g1 - R) ≤ 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 := by
  by_contra! bad
  have badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; omega
  rcases haway with haway0x0 | haway1x0 | haway2x0
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩ | ⟨hg1c3x0,hg1c3x1,hg1c3x2⟩
      · exact step2exterior0 badI hDeq hP haway0x0 hcf hchg hdl hep0 hg1c0x0 hg1c0x1 hloss hm ho hpeq hsc0x1 hsf
      · exact step2exterior1 badI hDeq hP haway0x0 hcf hchg hdl hep0 hg1c1x0 hg1c1x1 hloss hm ho hpeq hsc0x1 hsf
      · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
        · exact step2exterior2 hH hg1c2x0 hnear0x0
        · exact step2exterior3 badI hDeq hH hSeq hVeq ha haway0x0 hchg hdeq hdl hep0 hg1c2x0 hg1c2x2 hloss hm hnear1x0 hpeq hsc0x1 hsf hzd
        · exact step2exterior4 badI hDeq hH haway0x0 hchg hdl hep0 hg1c2x0 hg1c2x2 hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
        · exact step2exterior5 badI hDeq hP hcf hchg hdl hep0 hg1c2x0 hg1c2x2 hloss hm hnear3x0 ho hpeq hsc0x1 hsf
      · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
        · exact step2exterior6 hH hg1c3x0 hnear0x0
        · exact step2exterior7 badI hDeq hH hSeq hVeq ha haway0x0 hchgLo hdeq hdl hep0 hg1c3x0 hg1c3x2 hloss hm hnear1x0 hpeq hsc0x1 hsf hzd
        · exact step2exterior8 badI hDeq hH haway0x0 hchgLo hdl hep0 hg1c3x0 hg1c3x2 hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
        · exact step2exterior9 badI hDeq hP hcf hchgLo hdl hep0 hg1c3x2 hloss hm hnear3x0 ho hpeq hsc0x1 hsf
    · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩ | ⟨hg1c3x0,hg1c3x1,hg1c3x2⟩
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · exact step2exterior10 badI hDeq hP haway0x0 hcf hchg hcr0x0 hdl hep0 hg1c0x0 hg1c0x1 hloss hmcap ho hpeq hsc1x1 hsf hwr hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step2exterior11 badI hDeq hP haway0x0 hcf hchg hdl hep0 hg1c0x0 hg1c0x1 hloss hmcap ho hpe0x0 hpeq hsc1x1 hsf
          · exact step2exterior12 badI hDeq ha haway0x0 hchg hcr1x0 hdl hep0 hff hg1_0 hg1c0x1 hh hloss hmcap hpe1x0 hpeq hsc1x1 hsf hwr hyd hyy1
        · exact step2exterior13 badI hDeq hP haway0x0 hcf hchg hcr2x1 hdl hep0 hg1c0x0 hg1c0x1 hloss hmcap ho hpeq hsc1x1 hsf hwr hzd
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · exact step2exterior14 badI hDeq hP haway0x0 hcf hchg hcr0x0 hdl hep0 hg1c1x0 hg1c1x1 hloss hmcap ho hpeq hsc1x1 hsf hwr hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step2exterior15 badI hDeq hP haway0x0 hcf hchg hdl hep0 hg1c1x0 hg1c1x1 hloss ho hpe0x0 hpeq hsc1x0 hsc1x1 hsf
          · exact step2exterior16 badI hDeq hP ha haway0x0 hcf hchg hdl hep0 hff hg hg1c1x0 hg1c1x1 hh hmcap hpe1x0 hsf hwr hyy1
        · exact step2exterior17 badI hDeq hP haway0x0 hcf hchg hcr2x1 hdl hep0 hg1c1x0 hg1c1x1 hloss hmcap ho hpeq hsc1x1 hsf hwr hzd
      · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
        · exact step2exterior2 hH hg1c2x0 hnear0x0
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2exterior18 badI hDeq hH hSeq hVeq ha haway0x0 hchg hcr0x0 hdeq hdl hep0 hg1c2x0 hg1c2x2 hloss hnear1x0 hpe0x0 hpeq hsc1x1 hsf hwr hzd
            · exact step2exterior19 badI hDeq hH ha haway0x0 hchg hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hpe1x0 hpeq hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2exterior20 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2exterior21 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step2exterior22 badI hDeq hH haway0x0 hchg hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2exterior23 badI hDeq hH haway0x0 hchg hcr0x0 hdl hep0 hg1c2x0 hg1c2x1 hg1c2x2 hloss hnear2x0 ho hpe0x0 hpeq hsc1x1 hsf hwr hyd
            · exact step2exterior19 badI hDeq hH ha haway0x0 hchg hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hpe1x0 hpeq hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2exterior20 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2exterior21 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step2exterior22 badI hDeq hH haway0x0 hchg hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step2exterior24 badI hDeq hP hcf hchg hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hnear3x0 ho hpeq hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2exterior20 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2exterior21 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step2exterior22 badI hDeq hH haway0x0 hchg hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
        · exact step2exterior6 hH hg1c3x0 hnear0x0
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step2exterior25 badI hDeq hH hSeq hVeq ha haway0x0 hchgLo hcr0x0 hdeq hdl hep0 hg1c3x0 hg1c3x2 hloss hmcap hnear1x0 hpeq hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2exterior26 badI hDeq hH haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c3x0 hg1c3x1 hg1c3x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2exterior27 badI hDeq hH haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c3x0 hg1c3x1 hg1c3x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step2exterior28 badI hDeq hH haway0x0 hchgLo hcr2x0 hcr2x1 hdl hep0 hg1c3x0 hg1c3x2 hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step2exterior29 badI hDeq hH haway0x0 hchgLo hcr0x0 hdl hep0 hg1c3x0 hg1c3x2 hloss hmcap hnear2x0 ho hpeq hsc1x1 hsf hwr hyd hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2exterior26 badI hDeq hH haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c3x0 hg1c3x1 hg1c3x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2exterior27 badI hDeq hH haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c3x0 hg1c3x1 hg1c3x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step2exterior28 badI hDeq hH haway0x0 hchgLo hcr2x0 hcr2x1 hdl hep0 hg1c3x0 hg1c3x2 hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step2exterior30 badI hDeq hP hcf hchgLo hcr0x0 hdl hep0 hg1c3x2 hloss hmcap hnear3x0 ho hpeq hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2exterior26 badI hDeq hH haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c3x0 hg1c3x1 hg1c3x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2exterior27 badI hDeq hH haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c3x0 hg1c3x1 hg1c3x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step2exterior28 badI hDeq hH haway0x0 hchgLo hcr2x0 hcr2x1 hdl hep0 hg1c3x0 hg1c3x2 hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩ | ⟨hg1c3x0,hg1c3x1,hg1c3x2⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step2exterior31 badI hDeq hSeq hVeq haway1x0 hchg hdeq hg1c0x0 hg1c0x1 hlo hloss ho hpeq hratio hsc0x1 hsf hwp
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step2exterior32 badI hDeq hSeq hVeq haway1x0 hchg hcr0x0 hdeq hep0 hff hg hg1c0x0 hg1c0x1 hh hlo hloss hmcap hpe0x1 hpeq hratio hsc1x1 hsf hwr hyy1 hzd
          · exact step2exterior33 badI hDeq hSeq hVeq haway1x0 hchg hcr0x0 hdeq hff hg hg1c0x0 hg1c0x1 hh hlo hloss hmcap hpe1x0 hpeq hratio hsc1x1 hsf hwr hyy1 hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step2exterior34 badI hDeq hSeq hVeq haway1x0 hchg hdeq hep0 hff hg1c0x0 hg1c0x1 hh hlo hloss ho hpe0x0 hpe0x1 hpeq hratio hsc1x1 hsf hwp hyy1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step2exterior35 badI hDeq hSeq hVeq haway1x0 hcf hchg hdeq hg hg1c0x0 hg1c0x1 hlo hmp ho hpb0x1 hratio hsf hwp
            · exact step2exterior36 badI hDeq hSeq hVeq haway1x0 hcf hchg hdeq hep0 hg1c0x0 hg1c0x1 hh hlo hm hmp ho hpb1x1 hratio hsf hwp hwr
            · exact step2exterior37 badI hDeq hSeq hVeq haway1x0 hcf hchg hcr1x0 hdeq hep0 hff hg hg1_0 hg1c0x1 hh hlo hmp ho hpb2x1 hpe1x0 hratio hsf hwr hyd hyy1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step2exterior34 badI hDeq hSeq hVeq haway1x0 hchg hdeq hep0 hff hg1c0x0 hg1c0x1 hh hlo hloss ho hpe0x0 hpe0x1 hpeq hratio hsc1x1 hsf hwp hyy1
          · exact step2exterior38 badI hDeq hSeq hVeq haway1x0 hchg hcr2x1 hdeq hff hg1c0x0 hg1c0x1 hh hlo hloss hmcap hpe1x0 hpeq hratio hsc1x1 hsf hwp hwr hyy1 hzd
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step2exterior39 badI hDeq hP hSeq hVeq haway1x0 hcf hchg hdeq hg1c1x0 hg1c1x1 hlo hloss ho hpeq hratio hsc0x1 hsf
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step2exterior40 badI hDeq hP hSeq hVeq haway1x0 hcf hchg hdeq hep0 hff hg hg1c1x0 hg1c1x1 hh hlo hpe0x0 hpe0x1 hratio hsc1x0 hsf hwr hyy1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step2exterior41 badI hDeq hP hSeq hVeq haway1x0 hcf hchg hdeq hg hg1c1x0 hg1c1x1 hlo hmp ho hpb0x1 hratio hsf
          · exact step2exterior42 badI hDeq hP hSeq hVeq haway1x0 hcf hchg hdeq hep0 hg1c1x0 hg1c1x1 hh hlo hm hmp ho hpb1x1 hratio hsf hwr
          · exact step2exterior43 badI hDeq hP hSeq hVeq haway1x0 hcf hchg hdeq hep0 hg1c1x0 hg1c1x1 hh hlo hmp ho hpb2x0 hpb2x1 hratio hsc1x0 hsf hwr
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
        · exact step2exterior2 hH hg1c2x0 hnear0x0
        · exact step2exterior44 badI hDeq hH hSeq hVeq ha hchg hdeq hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hm hnear1x0 hpeq hsc0x1 hsf hzd
        · exact step2exterior45 badI hDeq hH hchg hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
        · exact step2exterior5 badI hDeq hP hcf hchg hdl hep0 hg1c2x0 hg1c2x2 hloss hm hnear3x0 ho hpeq hsc0x1 hsf
      · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
        · exact step2exterior2 hH hg1c2x0 hnear0x0
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2exterior46 badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hnear1x0 hpe0x0 hpeq hsc1x1 hsf hwr hzd
            · rcases hrg with hrg0x0 | hrg1x0
              · exact step2exterior47 badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hpe1x0 hpeq hratio hrg0x0 hsc1x1 hsf hwr hzd
              · exact step2exterior48 badI hDeq hH hSeq hVeq hchg hcr0x0 hdeq hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2exterior49 badI hDeq hH hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2exterior50 badI hDeq hH hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step2exterior51 badI hDeq hH hchg hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step2exterior52 badI hDeq hH hchg hdl hep0 hg hg1c2x0 hg1c2x2 hlo hloss hnear2x0 ho hpe0x0 hpeq hsc1x1 hsf hwr hyd
          · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
            · rcases hrg with hrg0x0 | hrg1x0
              · exact step2exterior47 badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hpe1x0 hpeq hratio hrg0x0 hsc1x1 hsf hwr hzd
              · exact step2exterior48 badI hDeq hH hSeq hVeq hchg hcr0x0 hdeq hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
            · exact step2exterior50 badI hDeq hH hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo hmcap ho hpe1x0 hsf hwr hyd hyy1
            · exact step2exterior51 badI hDeq hH hchg hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step2exterior24 badI hDeq hP hcf hchg hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hnear3x0 ho hpeq hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2exterior49 badI hDeq hH hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2exterior50 badI hDeq hH hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step2exterior51 badI hDeq hH hchg hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
        · exact step2exterior6 hH hg1c3x0 hnear0x0
        · exact step2exterior53 badI hDeq hH hSeq hVeq ha hchgLo hdeq hdl hep0 hg1c3x0 hg1c3x2 hlo hloss hm hnear1x0 hpeq hsc0x1 hsf hzd
        · exact step2exterior54 badI hDeq hH hchgLo hdl hep0 hg1c3x0 hg1c3x2 hlo hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
        · exact step2exterior9 badI hDeq hP hcf hchgLo hdl hep0 hg1c3x2 hloss hm hnear3x0 ho hpeq hsc0x1 hsf
      · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
        · exact step2exterior6 hH hg1c3x0 hnear0x0
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step2exterior55 badI hDeq hH hSeq hVeq ha hchgLo hcr0x0 hdeq hdl hep0 hg1c3x0 hg1c3x2 hlo hloss hmcap hnear1x0 hpeq hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2exterior56 badI hDeq hH hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c3x0 hg1c3x1 hg1c3x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2exterior57 badI hDeq hH hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c3x0 hg1c3x1 hg1c3x2 hh hlo hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step2exterior58 badI hDeq hH hchgLo hcr2x0 hcr2x1 hdl hep0 hg1c3x0 hg1c3x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step2exterior59 badI hDeq hH hchgLo hcr0x0 hdl hep0 hg1c3x0 hg1c3x2 hlo hloss hmcap hnear2x0 ho hpeq hsc1x1 hsf hwr hyd hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2exterior56 badI hDeq hH hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c3x0 hg1c3x1 hg1c3x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2exterior57 badI hDeq hH hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c3x0 hg1c3x1 hg1c3x2 hh hlo hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step2exterior58 badI hDeq hH hchgLo hcr2x0 hcr2x1 hdl hep0 hg1c3x0 hg1c3x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step2exterior30 badI hDeq hP hcf hchgLo hcr0x0 hdl hep0 hg1c3x2 hloss hmcap hnear3x0 ho hpeq hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2exterior56 badI hDeq hH hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c3x0 hg1c3x1 hg1c3x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2exterior57 badI hDeq hH hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c3x0 hg1c3x1 hg1c3x2 hh hlo hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step2exterior58 badI hDeq hH hchgLo hcr2x0 hcr2x1 hdl hep0 hg1c3x0 hg1c3x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩ | ⟨hg1c3x0,hg1c3x1,hg1c3x2⟩
    · exact step2exterior60 badI hDeq hH hSeq hVeq haway2x0 hchg hdeq hdl hep0 hg1c0x0 hg1c0x1 hlo hm ho hratio hsf hwp
    · exact step2exterior61 badI hDeq hH hP hSeq hVeq haway2x0 hcf hchg hdeq hdl hep0 hg1c1x0 hg1c1x1 hlo hm ho hratio hsf
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
        · exact step2exterior2 hH hg1c2x0 hnear0x0
        · exact step2exterior62 badI hH hSeq hVeq ha haway2x0 hchg hdeq hdl hep0 hg1c2x0 hg1c2x2 hlo hm hnear1x0 hratio hzd
        · exact step2exterior63 badI hDeq hH hSeq hVeq haway2x0 hchg hdeq hdl hep0 hg1c2x0 hg1c2x2 hlo hm hnear2x0 ho hratio hsf hyd
        · exact step2exterior64 badI hDeq hH hSeq hVeq haway2x0 hchg hdeq hdl hep0 hg1c2x0 hg1c2x2 hm hnear3x0 ho hratio hsf hwp
      · exact step2exterior65 badI hDeq hH hSeq hVeq haway2x0 hchg hcr1x0 hdeq hdl hep0 hg1c2x0 hg1c2x2 hlo hm ho hratio hsf hyd
      · exact step2exterior66 badI hDeq hH hSeq hVeq haway2x0 hchg hcr2x0 hcr2x1 hdeq hdl hep0 hg1c2x0 hg1c2x2 hlo hm ho hratio hsf hyd
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
        · exact step2exterior6 hH hg1c3x0 hnear0x0
        · exact step2exterior67 badI hH hSeq hVeq ha haway2x0 hchgLo hdeq hdl hep0 hg1c3x0 hg1c3x2 hlo hm hnear1x0 hratio hzd
        · exact step2exterior68 badI hDeq hH hSeq hVeq haway2x0 hchgLo hdeq hdl hep0 hg1c3x0 hg1c3x2 hlo hm hnear2x0 ho hratio hsf hyd
        · exact step2exterior69 badI hDeq hH hSeq hVeq haway2x0 hchgLo hdeq hdl hep0 hg1c3x2 hm hnear3x0 ho hratio hsf hwp
      · exact step2exterior70 badI hDeq hH hSeq hVeq haway2x0 hchgLo hcr1x0 hdeq hdl hep0 hg1c3x0 hg1c3x2 hlo hm ho hratio hsf hyd
      · exact step2exterior71 badI hDeq hH hSeq hVeq haway2x0 hchgLo hcr2x0 hcr2x1 hdeq hdl hep0 hg1c3x0 hg1c3x2 hlo hm ho hratio hsf hyd


private theorem step2high0 {o g1 P wp m zz e2 k loss R fw x ep chg lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hdl, hep0, hg1c0x0, hg1c0x1, hloss, hm, ho, hpeq, hsc0x1, hsf]

private theorem step2high1 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hcr0x0, hdl, hep0, hg1c0x0, hg1c0x1, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step2high2 {a o g1 wp m zz e2 k R x ep chg lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (ha : a = 0) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, ha, haway0x0, hchg, hdl, hep0, hg1c0x0, hg1c0x1, hm, ho, hpe0x1, hsf, hwp]

private theorem step2high3 {a o g1 wp m zz e2 th k R x ep chg lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (ha : a = 0) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, ha, haway0x0, hchg, hdl, hep0, hg1c0x0, hg1c0x1, hm, hmcap, ho, hpe1x0, hsf, hwp]

private theorem step2high4 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hcr2x1, hdl, hep0, hg1c0x0, hg1c0x1, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step2high5 {g1 H : ℤ} (hH : 16 ≤ H) (hg1c1x0 : g1 = H) (hnear0x0 : g1 = 0) : False := by
  linarith only [hH, hg1c1x0, hnear0x0]

private theorem step2high6 {a o g1 zd wp zz e2 k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpeq : fw = wp + (R - g1)) (hres : 0 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway0x0, hchg, hdeq, hg1c1x0, hg1c1x2, hloss, hnear1x0, hpeq, hres, hsc0x1, hsf, hzd]

private theorem step2high7 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway0x0, hchg, hcr0x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hnear1x0, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step2high8 {a o g g1 zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 0) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, haway0x0, hchg, hcr0x0, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hpe1x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step2high9 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step2high10 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step2high11 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr2x0, hcr2x1, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step2high12 {o g1 yd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hm, hnear2x0, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step2high13 {o g1 yd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hnear2x0, ho, hpe0x0, hpeq, hsc1x1, hsf, hyd]

private theorem step2high14 {o g1 P wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear3x0 : H ≤ lg) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  omega

private theorem step2high15 {a o g g1 zd P wp m zz e2 th k loss R fw x sc chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (ha : a = 0) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear3x0 : H ≤ lg) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hres : 0 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step2high16 {g1 H : ℤ} (hH : 16 ≤ H) (hg1c2x0 : 2 * H ≤ g1) (hnear0x0 : g1 = 0) : False := by
  linarith only [hH, hg1c2x0, hnear0x0]

private theorem step2high17 {a o g1 zd P wp zz e2 k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdeq : k = 2 * kr) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hres : 0 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, hVeq, ha, haway0x0, hcf, hchgLo, hdeq, hg1c2x0, hg1c2x2, hloss, hnear1x0, ho, hpeq, hres, hsc0x1, hsf, hzd]

private theorem step2high18 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hres : 0 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, hVeq, ha, haway0x0, hcf, hchgLo, hcr0x0, hdeq, hg1c2x0, hg1c2x2, hloss, hmcap, hnear1x0, ho, hpeq, hres, hsc1x1, hsf, hwr, hzd]

private theorem step2high19 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step2high20 {a o g g1 yd zd wp m zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 0) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, ha, haway0x0, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hg1c2x0, hg1c2x1, hg1c2x2, hmcap, ho, hpe1x0, hsf, hwr, hyd]

private theorem step2high21 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step2high22 {o g1 yd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hm, hnear2x0, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step2high23 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hnear2x0, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step2high24 {a o g1 P wp zz e2 k loss R fw x sc chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (ha : a = 0) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hnear3x0 : H ≤ lg) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hres : 0 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  omega

private theorem step2high25 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear3x0 : H ≤ lg) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step2high26 {o g1 zd wp zz e2 k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, haway1x0, hchg, hdeq, hg1c0x0, hg1c0x1, hlo, hloss, ho, hpeq, hratio, hsc0x1, hsf, hwp]

private theorem step2high27 {a o g1 zd wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, ha, haway1x0, hchg, hdeq, hep0, hg1c0x0, hg1c0x1, hlo, hm, ho, hpe0x1, hratio, hsf, hwp]

private theorem step2high28 {o g g1 zd P wp zz e2 k kr R x Vv sc pb chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hlo : -H ≤ 4 * lg) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb0x1 : pb = 0) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, haway1x0, hcf, hchg, hdeq, hg, hg1c0x0, hg1c0x1, hlo, hmp, ho, hpb0x1, hratio, hsf, hwp]

private theorem step2high29 {a h o g g1 zd P wp m zz e2 th k kr R x Vv sc ep pb chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, ha, haway1x0, hcf, hchg, hdeq, hep0, hg1c0x0, hg1c0x1, hh, hlo, hmcap, hmp, ho, hpb1x1, hpe1x0, hratio, hsf, hwp, hwr]

private theorem step2high30 {a h o g g1 zd P wp m yy zz e2 th k kr R x Vv sc ep pb chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hlo : -H ≤ 4 * lg) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb2x0 : 0 ≤ th - ep - h) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyy0 : 0 ≤ yy) : False := by
  omega

private theorem step2high31 {a o g1 zd wp m zz e2 k kr loss R fw x Vv sc ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hlo, hloss, hm, hnear1x0, hpeq, hsc0x1, hsf, hzd]

private theorem step2high32 {a o g1 yd zd wp zz e2 k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hVeq, ha, haway1x0, hchg, hdeq, hg1c1x0, hg1c1x2, hlo, hloss, hnear2x0, ho, hpeq, hratio, hres, hsc0x1, hsf, hyd]

private theorem step2high33 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hchg, hcr0x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hlo, hloss, hnear1x0, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step2high34 {a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1_0 : 0 ≤ g1) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg0x0 : 16 * az ≤ 5 * H) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th) (hff : a + h = 2 * o + yy) (hmp : g - R - pb ≤ P) (hcf : P = e2 + 2 * wp) (hres : 0 ≤ a + zz + 4 * sc) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hyy0 : 0 ≤ yy) (hyy1 : yy ≤ 1) (hep1 : 2 * ep - m ≤ 1) (hsc1x0 : th ≤ 2 * m) (hcr0x1 : g + zd ≤ g1 + yd) : False := by
  have kk : x+1-R≤kr := by
    have z : 2*(x-R)+1≤2*kr := by linarith
    omega
  have tx : 20*x-7*H = -8 := by
    have t : 20*x-7*H < -7 := by linarith
    have v : -8 ≤ 20*x-7*H := by linarith
    omega
  have df : 0≤3*x-H ∧ 3*x-H≤1 := by
    have low : -1<3*x-H := by linarith
    have high : 3*x-H≤1 := by linarith
    omega
  have t1 : 0 < x-az := by linarith
  have t2 : x-az < 2 := by linarith
  have t3 : x-az = 1 := by omega
  rcases (show 3*x-H=0 ∨ 3*x-H=1 by omega) with e|e <;> linarith

private theorem step2high35 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step2high36 {a o g g1 yd zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hVeq, ha, haway1x0, hchg, hcr0x0, hdeq, hep0, hg1c1x0, hg1c1x2, hlo, hloss, hnear2x0, ho, hpe0x0, hpeq, hratio, hres, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step2high37 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step2high38 {a o g g1 yd zd wp m zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 0) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, ha, hchg, hcr1x0, hcr1x1, hdl, hep0, hg1c1x0, hg1c1x1, hg1c1x2, hlo, hmcap, ho, hpe1x0, hsf, hwr, hyd]

private theorem step2high39 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr2x0, hcr2x1, hdl, hep0, hg1c1x0, hg1c1x2, hlo, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step2high40 {a o g1 zd P wp zz e2 k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdeq : k = 2 * kr) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hres : 0 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, hVeq, ha, hcf, hchgLo, hdeq, hg1c2x0, hg1c2x2, hlo, hloss, hnear1x0, ho, hpeq, hres, hsc0x1, hsf, hzd]

private theorem step2high41 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hres : 0 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, hVeq, ha, hcf, hchgLo, hcr0x0, hdeq, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, hnear1x0, ho, hpeq, hres, hsc1x1, hsf, hwr, hzd]

private theorem step2high42 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step2high43 {a o g g1 yd zd wp m zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 0) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, ha, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hg1c2x0, hg1c2x1, hg1c2x2, hlo, hmcap, ho, hpe1x0, hsf, hwr, hyd]

private theorem step2high44 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step2high45 {o g1 yd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hm, hnear2x0, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step2high46 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, hnear2x0, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step2high47 {o g1 zd wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (ho : 0 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway2x0, hchg, hdeq, hdl, hep0, hg1c0x0, hg1c0x1, hlo, hm, ho, hratio, hsf, hwp]

private theorem step2high48 {a g1 zd zz k kr R x Vv sc chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hH, hSeq, hVeq, ha, haway2x0, hchg, hdeq, hg1c1x0, hg1c1x2, hlo, hnear1x0, hratio, hres, hzd]

private theorem step2high49 {a o g1 yd zd wp zz e2 k kr R x Vv sc chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : 0 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway2x0, hchg, hdeq, hg1c1x0, hg1c1x2, hlo, hnear2x0, ho, hratio, hres, hsf, hyd]

private theorem step2high50 {o g1 zd wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hm : 0 ≤ m) (hnear3x0 : H ≤ lg) (ho : 0 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway2x0, hchg, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hm, hnear3x0, ho, hratio, hsf, hwp]

private theorem step2high51 {a g1 zd zz k kr R x Vv sc chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchgLo : g1 - H ≤ chg) (hdeq : k = 2 * kr) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hH, hSeq, hVeq, ha, haway2x0, hchgLo, hdeq, hg1c2x0, hg1c2x2, hlo, hnear1x0, hratio, hres, hzd]

private theorem step2high52 {a o g1 yd zd wp zz e2 k kr R x Vv sc chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchgLo : g1 - H ≤ chg) (hdeq : k = 2 * kr) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : 0 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway2x0, hchgLo, hdeq, hg1c2x0, hg1c2x2, hlo, hnear2x0, ho, hratio, hres, hsf, hyd]

private theorem step2high53 {o g1 zd wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchgLo : g1 - H ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x2 : zz = 1) (hm : 0 ≤ m) (hnear3x0 : H ≤ lg) (ho : 0 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway2x0, hchgLo, hdeq, hdl, hep0, hg1c2x2, hm, hnear3x0, ho, hratio, hsf, hwp]

private theorem leaf2_high_int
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
    10 * (g1 - R) ≤ 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 := by
  by_contra! bad
  have badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; omega
  rcases haway with haway0x0 | haway1x0 | haway2x0
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step2high0 badI hDeq hP haway0x0 hcf hchg hdl hep0 hg1c0x0 hg1c0x1 hloss hm ho hpeq hsc0x1 hsf
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · exact step2high1 badI hDeq hP haway0x0 hcf hchg hcr0x0 hdl hep0 hg1c0x0 hg1c0x1 hloss hmcap ho hpeq hsc1x1 hsf hwr hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step2high2 badI hDeq ha haway0x0 hchg hdl hep0 hg1c0x0 hg1c0x1 hm ho hpe0x1 hsf hwp
          · exact step2high3 badI hDeq ha haway0x0 hchg hdl hep0 hg1c0x0 hg1c0x1 hm hmcap ho hpe1x0 hsf hwp
        · exact step2high4 badI hDeq hP haway0x0 hcf hchg hcr2x1 hdl hep0 hg1c0x0 hg1c0x1 hloss hmcap ho hpeq hsc1x1 hsf hwr hzd
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
      · exact step2high5 hH hg1c1x0 hnear0x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2high6 badI hDeq hH hSeq hVeq ha haway0x0 hchg hdeq hg1c1x0 hg1c1x2 hloss hnear1x0 hpeq hres hsc0x1 hsf hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2high7 badI hDeq hH hSeq hVeq ha haway0x0 hchg hcr0x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hloss hnear1x0 hpe0x0 hpeq hsc1x1 hsf hwr hzd
            · exact step2high8 badI hDeq hH ha haway0x0 hchg hcr0x0 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hpe1x0 hpeq hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2high9 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2high10 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step2high11 badI hDeq hH haway0x0 hchg hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2high12 badI hDeq hH haway0x0 hchg hdl hep0 hg1c1x0 hg1c1x2 hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step2high13 badI hDeq hH haway0x0 hchg hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hnear2x0 ho hpe0x0 hpeq hsc1x1 hsf hyd
          · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
            · exact step2high8 badI hDeq hH ha haway0x0 hchg hcr0x0 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hpe1x0 hpeq hsc1x1 hsf hwr hzd
            · exact step2high10 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
            · exact step2high11 badI hDeq hH haway0x0 hchg hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2high14 badI hDeq hP hcf hchg hdl hep0 hg1c1x0 hg1c1x2 hloss hm hnear3x0 ho hpeq hsc0x1 hsf
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step2high15 badI hDeq hP hSeq ha hcf hchg hcr0x0 hg1c1x0 hg1c1x2 hloss hmcap hnear3x0 ho hpeq hres hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2high9 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2high10 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step2high11 badI hDeq hH haway0x0 hchg hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
      · exact step2high16 hH hg1c2x0 hnear0x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2high17 badI hDeq hH hP hVeq ha haway0x0 hcf hchgLo hdeq hg1c2x0 hg1c2x2 hloss hnear1x0 ho hpeq hres hsc0x1 hsf hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step2high18 badI hDeq hH hP hVeq ha haway0x0 hcf hchgLo hcr0x0 hdeq hg1c2x0 hg1c2x2 hloss hmcap hnear1x0 ho hpeq hres hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2high19 badI hDeq hH haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2high20 badI hDeq hH ha haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hg1c2x0 hg1c2x1 hg1c2x2 hmcap ho hpe1x0 hsf hwr hyd
          · exact step2high21 badI hDeq hH haway0x0 hchgLo hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2high22 badI hDeq hH haway0x0 hchgLo hdl hep0 hg1c2x0 hg1c2x2 hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step2high23 badI hDeq hH haway0x0 hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hnear2x0 ho hpeq hsc1x1 hsf hwr hyd hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2high19 badI hDeq hH haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2high20 badI hDeq hH ha haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hg1c2x0 hg1c2x1 hg1c2x2 hmcap ho hpe1x0 hsf hwr hyd
          · exact step2high21 badI hDeq hH haway0x0 hchgLo hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2high24 badI hDeq hP hSeq ha hcf hchgLo hg1c2x2 hloss hnear3x0 ho hpeq hres hsc0x1 hsf
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step2high25 badI hDeq hP hcf hchgLo hcr0x0 hdl hep0 hg1c2x2 hloss hmcap hnear3x0 ho hpeq hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2high19 badI hDeq hH haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2high20 badI hDeq hH ha haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hg1c2x0 hg1c2x1 hg1c2x2 hmcap ho hpe1x0 hsf hwr hyd
          · exact step2high21 badI hDeq hH haway0x0 hchgLo hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step2high26 badI hDeq hSeq hVeq haway1x0 hchg hdeq hg1c0x0 hg1c0x1 hlo hloss ho hpeq hratio hsc0x1 hsf hwp
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step2high27 badI hDeq hSeq hVeq ha haway1x0 hchg hdeq hep0 hg1c0x0 hg1c0x1 hlo hm ho hpe0x1 hratio hsf hwp
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step2high28 badI hDeq hSeq hVeq haway1x0 hcf hchg hdeq hg hg1c0x0 hg1c0x1 hlo hmp ho hpb0x1 hratio hsf hwp
          · exact step2high29 badI hDeq hSeq hVeq ha haway1x0 hcf hchg hdeq hep0 hg1c0x0 hg1c0x1 hh hlo hmcap hmp ho hpb1x1 hpe1x0 hratio hsf hwp hwr
          · exact step2high30 badI hDeq hSeq hVeq ha haway1x0 hcf hchg hdeq hep0 hff hg1c0x0 hg1c0x1 hlo hmp ho hpb2x0 hpb2x1 hpe1x0 hratio hsf hwp hwr hyy0
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
        · exact step2high5 hH hg1c1x0 hnear0x0
        · exact step2high31 badI hDeq hH hSeq hVeq ha hchg hdeq hdl hep0 hg1c1x0 hg1c1x2 hlo hloss hm hnear1x0 hpeq hsc0x1 hsf hzd
        · exact step2high32 badI hDeq hH hVeq ha haway1x0 hchg hdeq hg1c1x0 hg1c1x2 hlo hloss hnear2x0 ho hpeq hratio hres hsc0x1 hsf hyd
        · exact step2high14 badI hDeq hP hcf hchg hdl hep0 hg1c1x0 hg1c1x2 hloss hm hnear3x0 ho hpeq hsc0x1 hsf
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
          · exact step2high5 hH hg1c1x0 hnear0x0
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2high33 badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hlo hloss hnear1x0 hpe0x0 hpeq hsc1x1 hsf hwr hzd
            · rcases hrg with hrg0x0 | hrg1x0
              · exact step2high34 badI hDeq hSeq hVeq ha hchg hcr0x0 hdeq hdl hep0 hg1_0 hg1c1x0 hg1c1x1 hg1c1x2 hlo hloss hpe1x0 hpeq hratio hrg0x0 hsc1x1 hsf hwr hh ho hg hyd hzd hP hwp hm hmcap hff hmp hcf hres hH hchgLo hyy0 hyy1 hep1 hsc1x0 hcr0x1
              · exact step2high35 badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq hg1c1x0 hg1c1x2 hlo hloss hmcap hpe1x0 hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2high36 badI hDeq hH hVeq ha haway1x0 hchg hcr0x0 hdeq hep0 hg1c1x0 hg1c1x2 hlo hloss hnear2x0 ho hpe0x0 hpeq hratio hres hsc1x1 hsf hwr hyd hzd
            · rcases hrg with hrg0x0 | hrg1x0
              · exact step2high34 badI hDeq hSeq hVeq ha hchg hcr0x0 hdeq hdl hep0 hg1_0 hg1c1x0 hg1c1x1 hg1c1x2 hlo hloss hpe1x0 hpeq hratio hrg0x0 hsc1x1 hsf hwr hh ho hg hyd hzd hP hwp hm hmcap hff hmp hcf hres hH hchgLo hyy0 hyy1 hep1 hsc1x0 hcr0x1
              · exact step2high35 badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq hg1c1x0 hg1c1x2 hlo hloss hmcap hpe1x0 hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
          · exact step2high15 badI hDeq hP hSeq ha hcf hchg hcr0x0 hg1c1x0 hg1c1x2 hloss hmcap hnear3x0 ho hpeq hres hsc1x1 hsf hwr hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step2high37 badI hDeq hH hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · exact step2high38 badI hDeq hH ha hchg hcr1x0 hcr1x1 hdl hep0 hg1c1x0 hg1c1x1 hg1c1x2 hlo hmcap ho hpe1x0 hsf hwr hyd
        · exact step2high39 badI hDeq hH hchg hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
      · exact step2high16 hH hg1c2x0 hnear0x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2high40 badI hDeq hH hP hVeq ha hcf hchgLo hdeq hg1c2x0 hg1c2x2 hlo hloss hnear1x0 ho hpeq hres hsc0x1 hsf hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step2high41 badI hDeq hH hP hVeq ha hcf hchgLo hcr0x0 hdeq hg1c2x0 hg1c2x2 hlo hloss hmcap hnear1x0 ho hpeq hres hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2high42 badI hDeq hH hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2high43 badI hDeq hH ha hchgLo hcr1x0 hcr1x1 hdl hep0 hg1c2x0 hg1c2x1 hg1c2x2 hlo hmcap ho hpe1x0 hsf hwr hyd
          · exact step2high44 badI hDeq hH hchgLo hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2high45 badI hDeq hH hchgLo hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step2high46 badI hDeq hH hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap hnear2x0 ho hpeq hsc1x1 hsf hwr hyd hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2high42 badI hDeq hH hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2high43 badI hDeq hH ha hchgLo hcr1x0 hcr1x1 hdl hep0 hg1c2x0 hg1c2x1 hg1c2x2 hlo hmcap ho hpe1x0 hsf hwr hyd
          · exact step2high44 badI hDeq hH hchgLo hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2high24 badI hDeq hP hSeq ha hcf hchgLo hg1c2x2 hloss hnear3x0 ho hpeq hres hsc0x1 hsf
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step2high25 badI hDeq hP hcf hchgLo hcr0x0 hdl hep0 hg1c2x2 hloss hmcap hnear3x0 ho hpeq hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2high42 badI hDeq hH hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2high43 badI hDeq hH ha hchgLo hcr1x0 hcr1x1 hdl hep0 hg1c2x0 hg1c2x1 hg1c2x2 hlo hmcap ho hpe1x0 hsf hwr hyd
          · exact step2high44 badI hDeq hH hchgLo hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · exact step2high47 badI hDeq hH hSeq hVeq haway2x0 hchg hdeq hdl hep0 hg1c0x0 hg1c0x1 hlo hm ho hratio hsf hwp
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
      · exact step2high5 hH hg1c1x0 hnear0x0
      · exact step2high48 badI hH hSeq hVeq ha haway2x0 hchg hdeq hg1c1x0 hg1c1x2 hlo hnear1x0 hratio hres hzd
      · exact step2high49 badI hDeq hH hSeq hVeq ha haway2x0 hchg hdeq hg1c1x0 hg1c1x2 hlo hnear2x0 ho hratio hres hsf hyd
      · exact step2high50 badI hDeq hH hSeq hVeq haway2x0 hchg hdeq hdl hep0 hg1c1x0 hg1c1x2 hm hnear3x0 ho hratio hsf hwp
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
      · exact step2high16 hH hg1c2x0 hnear0x0
      · exact step2high51 badI hH hSeq hVeq ha haway2x0 hchgLo hdeq hg1c2x0 hg1c2x2 hlo hnear1x0 hratio hres hzd
      · exact step2high52 badI hDeq hH hSeq hVeq ha haway2x0 hchgLo hdeq hg1c2x0 hg1c2x2 hlo hnear2x0 ho hratio hres hsf hyd
      · exact step2high53 badI hDeq hH hSeq hVeq haway2x0 hchgLo hdeq hdl hep0 hg1c2x2 hm hnear3x0 ho hratio hsf hwp


private theorem step2exception0 {o g1 P wp m zz e2 k loss R fw x ep chg lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hdl, hep0, hg1c0x0, hg1c0x1, hloss, hm, ho, hpeq, hsc0x1, hsf]

private theorem step2exception1 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hcr0x0, hdl, hep0, hg1c0x0, hg1c0x1, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step2exception2 {o g1 P wp m zz e2 th k loss R fw x ep chg lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hdl, hep0, hg1c0x0, hg1c0x1, hloss, hmcap, ho, hpe0x0, hpeq, hsc1x1, hsf]

private theorem step2exception3 {a h o g g1 yd wp m yy zz e2 th k loss R fw x ep chg lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1_0 : 0 ≤ g1) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step2exception4 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hcr2x1, hdl, hep0, hg1c0x0, hg1c0x1, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step2exception5 {g1 H : ℤ} (hH : 16 ≤ H) (hg1c1x0 : g1 = H) (hnear0x0 : g1 = 0) : False := by
  linarith only [hH, hg1c1x0, hnear0x0]

private theorem step2exception6 {a o g1 zd wp zz e2 k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpeq : fw = wp + (R - g1)) (hres : 0 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway0x0, hchg, hdeq, hg1c1x0, hg1c1x2, hloss, hnear1x0, hpeq, hres, hsc0x1, hsf, hzd]

private theorem step2exception7 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway0x0, hchg, hcr0x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hnear1x0, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step2exception8 {a o g g1 zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 1 ≤ a) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, haway0x0, hchg, hcr0x0, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hpe1x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step2exception9 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step2exception10 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step2exception11 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr2x0, hcr2x1, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step2exception12 {o g1 yd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hm, hnear2x0, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step2exception13 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr0x0, hdl, hep0, hg1c1x0, hg1c1x1, hg1c1x2, hloss, hnear2x0, ho, hpe0x0, hpeq, hsc1x1, hsf, hwr, hyd]

private theorem step2exception14 {o g1 P wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear3x0 : H ≤ lg) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  omega

private theorem step2exception15 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear3x0 : H ≤ lg) (hpeq : fw = wp + (R - g1)) (hsc1x0 : th ≤ 2 * m) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step2exception16 {g1 H : ℤ} (hH : 16 ≤ H) (hg1c2x0 : 2 * H ≤ g1) (hnear0x0 : g1 = 0) : False := by
  linarith only [hH, hg1c2x0, hnear0x0]

private theorem step2exception17 {a o g1 zd P wp zz e2 k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdeq : k = 2 * kr) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hres : 0 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, hVeq, ha, haway0x0, hcf, hchgLo, hdeq, hg1c2x0, hg1c2x2, hloss, hnear1x0, ho, hpeq, hres, hsc0x1, hsf, hzd]

private theorem step2exception18 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg : 0 ≤ g) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hres : 0 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hVeq, ha, haway0x0, hchgLo, hcr0x0, hdeq, hg, hg1c2x0, hg1c2x2, hloss, hmcap, hnear1x0, ho, hpeq, hres, hsc1x1, hsf, hwr, hzd]

private theorem step2exception19 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step2exception20 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step2exception21 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step2exception22 {o g1 yd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hm, hnear2x0, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step2exception23 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hnear2x0, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step2exception24 {o g1 P wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear3x0 : H ≤ lg) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  omega

private theorem step2exception25 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (ha : 1 ≤ a) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear3x0 : H ≤ lg) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step2exception26 {a h o g1 zd wp yy zz e2 k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, ha, haway1x0, hchg, hdeq, hff, hg1c0x0, hg1c0x1, hh, hlo, hloss, hpeq, hratio, hsc0x1, hsf, hwp, hyy1]

private theorem step2exception27 {a h o g1 zd wp m yy zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hpe0x0 : ep ≤ th - m) (hpe0x1 : ep ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step2exception28 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc pb chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, ha, haway1x0, hcf, hchg, hdeq, hg1c0x0, hg1c0x1, hlo, hloss, hmcap, hmp, hpb0x1, hpe1x0, hpeq, hratio, hsc1x1, hsf, hwr]

private theorem step2exception29 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, ha, haway1x0, hcf, hchg, hdeq, hep0, hg1c0x0, hg1c0x1, hh, hlo, hloss, hmp, ho, hpb1x1, hpe1x0, hpeq, hratio, hsc1x1, hsf, hwp, hwr]

private theorem step2exception30 {h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb2x0 : 0 ≤ th - ep - h) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  omega

private theorem step2exception31 {a o g1 zd wp m zz e2 k kr loss R fw x Vv sc ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hlo, hloss, hm, hnear1x0, hpeq, hsc0x1, hsf, hzd]

private theorem step2exception32 {a h o g1 yd zd wp yy zz e2 k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hVeq, haway1x0, hchg, hdeq, hff, hg1c1x0, hg1c1x2, hh, hlo, hloss, hnear2x0, ho, hpeq, hratio, hres, hsc0x1, hsf, hyd, hyy1]

private theorem step2exception33 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hchg, hcr0x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hlo, hloss, hnear1x0, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step2exception34 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (heven0x0 : 16 * az ≤ 5 * H) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hchg, hcr0x0, hdeq, hdl, hep0, heven0x0, hg1c1x0, hg1c1x2, hlo, hloss, hpe1x0, hpeq, hratio, hsc1x1, hsf, hwr, hzd]

private theorem step2exception35 {o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (heven1x0 : 7 * H ≤ 16 * az) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, hchg, hcr0x0, hdeq, hdl, hep0, heven1x0, hg1c1x0, hg1c1x2, hlo, hloss, hmcap, hpeq, hratio, hsc1x1, hsf, hwr, hzd]

private theorem step2exception36 {a o g g1 zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 1 ≤ a) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (heven2x0 : 0 ≤ lg) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, hchg, hcr0x0, hdl, hep0, heven2x0, hg1c1x0, hg1c1x2, hloss, hmcap, hpe1x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step2exception37 {a h o g g1 yd zd wp m yy zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hVeq, haway1x0, hchg, hcr0x0, hdeq, hep0, hff, hg1c1x0, hg1c1x2, hh, hlo, hloss, hnear2x0, ho, hpe0x0, hpeq, hratio, hres, hsc1x1, hsf, hwr, hyd, hyy1, hzd]

private theorem step2exception38 {o g1 yd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr1x0, hdl, hep0, hg1c1x0, hg1c1x2, hlo, hloss, hm, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step2exception39 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step2exception40 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hlo, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step2exception41 {o g g1 yd zd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr2x0, hcr2x1, hdl, hep0, hg1c1x0, hg1c1x2, hlo, hloss, hm, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step2exception42 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr2x0, hcr2x1, hdl, hep0, hg1c1x0, hg1c1x2, hlo, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step2exception43 {a o g1 zd P wp zz e2 k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdeq : k = 2 * kr) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hres : 0 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, hVeq, ha, hcf, hchgLo, hdeq, hg1c2x0, hg1c2x2, hlo, hloss, hnear1x0, ho, hpeq, hres, hsc0x1, hsf, hzd]

private theorem step2exception44 {o g1 yd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hm, hnear2x0, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step2exception45 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg : 0 ≤ g) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hres : 0 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hVeq, ha, hchgLo, hcr0x0, hdeq, hg, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, hnear1x0, ho, hpeq, hres, hsc1x1, hsf, hwr, hzd]

private theorem step2exception46 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr0x0, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, hnear2x0, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step2exception47 {a o g g1 zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 1 ≤ a) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, hpe1x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step2exception48 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step2exception49 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step2exception50 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step2exception51 {o g1 zd wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (ho : 0 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway2x0, hchg, hdeq, hdl, hep0, hg1c0x0, hg1c0x1, hlo, hm, ho, hratio, hsf, hwp]

private theorem step2exception52 {a g1 zd zz k kr R x Vv sc chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hH, hSeq, hVeq, ha, haway2x0, hchg, hdeq, hg1c1x0, hg1c1x2, hlo, hnear1x0, hratio, hres, hzd]

private theorem step2exception53 {a h o g1 yd zd wp yy zz e2 k kr R x Vv sc chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway2x0, hchg, hdeq, hff, hg1c1x0, hg1c1x2, hh, hlo, hnear2x0, hratio, hres, hsf, hyd, hyy1]

private theorem step2exception54 {o g1 zd wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hm : 0 ≤ m) (hnear3x0 : H ≤ lg) (ho : 0 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway2x0, hchg, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hm, hnear3x0, ho, hratio, hsf, hwp]

private theorem step2exception55 {a g1 zd zz k kr R x Vv sc chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchgLo : g1 - H ≤ chg) (hdeq : k = 2 * kr) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hH, hSeq, hVeq, ha, haway2x0, hchgLo, hdeq, hg1c2x0, hg1c2x2, hlo, hnear1x0, hratio, hres, hzd]

private theorem step2exception56 {a h o g1 yd zd wp yy zz e2 k kr R x Vv sc chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchgLo : g1 - H ≤ chg) (hdeq : k = 2 * kr) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 4 * lg) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway2x0, hchgLo, hdeq, hff, hg1c2x0, hg1c2x2, hh, hlo, hnear2x0, hratio, hres, hsf, hyd, hyy1]

private theorem step2exception57 {o g1 zd wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchgLo : g1 - H ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x2 : zz = 1) (hm : 0 ≤ m) (hnear3x0 : H ≤ lg) (ho : 0 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway2x0, hchgLo, hdeq, hdl, hep0, hg1c2x2, hm, hnear3x0, ho, hratio, hsf, hwp]

private theorem leaf2_exception_int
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
    10 * (g1 - R) ≤ 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 := by
  by_contra! bad
  have badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (0) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; omega
  rcases haway with haway0x0 | haway1x0 | haway2x0
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step2exception0 badI hDeq hP haway0x0 hcf hchg hdl hep0 hg1c0x0 hg1c0x1 hloss hm ho hpeq hsc0x1 hsf
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · exact step2exception1 badI hDeq hP haway0x0 hcf hchg hcr0x0 hdl hep0 hg1c0x0 hg1c0x1 hloss hmcap ho hpeq hsc1x1 hsf hwr hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step2exception2 badI hDeq hP haway0x0 hcf hchg hdl hep0 hg1c0x0 hg1c0x1 hloss hmcap ho hpe0x0 hpeq hsc1x1 hsf
          · exact step2exception3 badI hDeq haway0x0 hchg hcr1x0 hdl hep0 hff hg1_0 hg1c0x1 hh hloss hmcap ho hpe1x0 hpeq hsc1x1 hsf hwr hyd hyy1
        · exact step2exception4 badI hDeq hP haway0x0 hcf hchg hcr2x1 hdl hep0 hg1c0x0 hg1c0x1 hloss hmcap ho hpeq hsc1x1 hsf hwr hzd
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
      · exact step2exception5 hH hg1c1x0 hnear0x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2exception6 badI hDeq hH hSeq hVeq ha haway0x0 hchg hdeq hg1c1x0 hg1c1x2 hloss hnear1x0 hpeq hres hsc0x1 hsf hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2exception7 badI hDeq hH hSeq hVeq ha haway0x0 hchg hcr0x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hloss hnear1x0 hpe0x0 hpeq hsc1x1 hsf hwr hzd
            · exact step2exception8 badI hDeq hH ha haway0x0 hchg hcr0x0 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hpe1x0 hpeq hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2exception9 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2exception10 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step2exception11 badI hDeq hH haway0x0 hchg hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2exception12 badI hDeq hH haway0x0 hchg hdl hep0 hg1c1x0 hg1c1x2 hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2exception13 badI hDeq hH haway0x0 hchg hcr0x0 hdl hep0 hg1c1x0 hg1c1x1 hg1c1x2 hloss hnear2x0 ho hpe0x0 hpeq hsc1x1 hsf hwr hyd
            · exact step2exception8 badI hDeq hH ha haway0x0 hchg hcr0x0 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hpe1x0 hpeq hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2exception9 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2exception10 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step2exception11 badI hDeq hH haway0x0 hchg hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2exception14 badI hDeq hP hcf hchg hdl hep0 hg1c1x0 hg1c1x2 hloss hm hnear3x0 ho hpeq hsc0x1 hsf
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step2exception15 badI hDeq hchg hcr0x0 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hnear3x0 hpeq hsc1x0 hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2exception9 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2exception10 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step2exception11 badI hDeq hH haway0x0 hchg hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
      · exact step2exception16 hH hg1c2x0 hnear0x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2exception17 badI hDeq hH hP hVeq ha haway0x0 hcf hchgLo hdeq hg1c2x0 hg1c2x2 hloss hnear1x0 ho hpeq hres hsc0x1 hsf hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step2exception18 badI hDeq hH hVeq ha haway0x0 hchgLo hcr0x0 hdeq hg hg1c2x0 hg1c2x2 hloss hmcap hnear1x0 ho hpeq hres hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2exception19 badI hDeq hH haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2exception20 badI hDeq hH haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step2exception21 badI hDeq hH haway0x0 hchgLo hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2exception22 badI hDeq hH haway0x0 hchgLo hdl hep0 hg1c2x0 hg1c2x2 hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step2exception23 badI hDeq hH haway0x0 hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hnear2x0 ho hpeq hsc1x1 hsf hwr hyd hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2exception19 badI hDeq hH haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2exception20 badI hDeq hH haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step2exception21 badI hDeq hH haway0x0 hchgLo hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2exception24 badI hDeq hP hcf hchgLo hdl hep0 hg1c2x2 hloss hm hnear3x0 ho hpeq hsc0x1 hsf
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step2exception25 badI hDeq hP ha hcf hchgLo hcr0x0 hdl hep0 hff hg1c2x2 hh hloss hmcap hnear3x0 hpeq hsc1x1 hsf hwr hyy1 hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2exception19 badI hDeq hH haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2exception20 badI hDeq hH haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step2exception21 badI hDeq hH haway0x0 hchgLo hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step2exception26 badI hDeq hSeq hVeq ha haway1x0 hchg hdeq hff hg1c0x0 hg1c0x1 hh hlo hloss hpeq hratio hsc0x1 hsf hwp hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step2exception27 badI hDeq hSeq hVeq ha haway1x0 hchg hdeq hep0 hff hg1c0x0 hg1c0x1 hh hlo hloss hpe0x0 hpe0x1 hpeq hratio hsc1x1 hsf hwp hyy1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step2exception28 badI hDeq hSeq hVeq ha haway1x0 hcf hchg hdeq hg1c0x0 hg1c0x1 hlo hloss hmcap hmp hpb0x1 hpe1x0 hpeq hratio hsc1x1 hsf hwr
          · exact step2exception29 badI hDeq hSeq hVeq ha haway1x0 hcf hchg hdeq hep0 hg1c0x0 hg1c0x1 hh hlo hloss hmp ho hpb1x1 hpe1x0 hpeq hratio hsc1x1 hsf hwp hwr
          · exact step2exception30 badI hDeq hP hSeq hVeq haway1x0 hcf hchg hdeq hep0 hg1c0x0 hg1c0x1 hh hlo hloss hmp ho hpb2x0 hpb2x1 hpeq hratio hsc1x1 hsf hwr
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
          · exact step2exception5 hH hg1c1x0 hnear0x0
          · exact step2exception31 badI hDeq hH hSeq hVeq ha hchg hdeq hdl hep0 hg1c1x0 hg1c1x2 hlo hloss hm hnear1x0 hpeq hsc0x1 hsf hzd
          · exact step2exception32 badI hDeq hH hVeq haway1x0 hchg hdeq hff hg1c1x0 hg1c1x2 hh hlo hloss hnear2x0 ho hpeq hratio hres hsc0x1 hsf hyd hyy1
          · exact step2exception14 badI hDeq hP hcf hchg hdl hep0 hg1c1x0 hg1c1x2 hloss hm hnear3x0 ho hpeq hsc0x1 hsf
        · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
          · exact step2exception5 hH hg1c1x0 hnear0x0
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2exception33 badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hlo hloss hnear1x0 hpe0x0 hpeq hsc1x1 hsf hwr hzd
            · rcases heven with heven0x0 | heven1x0 | heven2x0
              · exact step2exception34 badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq hdl hep0 heven0x0 hg1c1x0 hg1c1x2 hlo hloss hpe1x0 hpeq hratio hsc1x1 hsf hwr hzd
              · exact step2exception35 badI hDeq hH hSeq hVeq hchg hcr0x0 hdeq hdl hep0 heven1x0 hg1c1x0 hg1c1x2 hlo hloss hmcap hpeq hratio hsc1x1 hsf hwr hzd
              · exact step2exception36 badI hDeq hH ha hchg hcr0x0 hdl hep0 heven2x0 hg1c1x0 hg1c1x2 hloss hmcap hpe1x0 hpeq hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2exception37 badI hDeq hH hVeq haway1x0 hchg hcr0x0 hdeq hep0 hff hg1c1x0 hg1c1x2 hh hlo hloss hnear2x0 ho hpe0x0 hpeq hratio hres hsc1x1 hsf hwr hyd hyy1 hzd
            · rcases heven with heven0x0 | heven1x0 | heven2x0
              · exact step2exception34 badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq hdl hep0 heven0x0 hg1c1x0 hg1c1x2 hlo hloss hpe1x0 hpeq hratio hsc1x1 hsf hwr hzd
              · exact step2exception35 badI hDeq hH hSeq hVeq hchg hcr0x0 hdeq hdl hep0 heven1x0 hg1c1x0 hg1c1x2 hlo hloss hmcap hpeq hratio hsc1x1 hsf hwr hzd
              · exact step2exception36 badI hDeq hH ha hchg hcr0x0 hdl hep0 heven2x0 hg1c1x0 hg1c1x2 hloss hmcap hpe1x0 hpeq hsc1x1 hsf hwr hzd
          · exact step2exception15 badI hDeq hchg hcr0x0 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hnear3x0 hpeq hsc1x0 hsc1x1 hsf hwr hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2exception38 badI hDeq hH hchg hcr1x0 hdl hep0 hg1c1x0 hg1c1x2 hlo hloss hm ho hpeq hsc0x1 hsf hyd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step2exception39 badI hDeq hH hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · exact step2exception40 badI hDeq hH hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hlo hmcap ho hpe1x0 hsf hwr hyd hyy1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2exception41 badI hDeq hH hchg hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hlo hloss hm ho hpeq hsc0x1 hsf hyd
        · exact step2exception42 badI hDeq hH hchg hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
        · exact step2exception16 hH hg1c2x0 hnear0x0
        · exact step2exception43 badI hDeq hH hP hVeq ha hcf hchgLo hdeq hg1c2x0 hg1c2x2 hlo hloss hnear1x0 ho hpeq hres hsc0x1 hsf hzd
        · exact step2exception44 badI hDeq hH hchgLo hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
        · exact step2exception24 badI hDeq hP hcf hchgLo hdl hep0 hg1c2x2 hloss hm hnear3x0 ho hpeq hsc0x1 hsf
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
            · exact step2exception16 hH hg1c2x0 hnear0x0
            · exact step2exception45 badI hDeq hH hVeq ha hchgLo hcr0x0 hdeq hg hg1c2x0 hg1c2x2 hlo hloss hmcap hnear1x0 ho hpeq hres hsc1x1 hsf hwr hzd
            · exact step2exception46 badI hDeq hH hchgLo hcr0x0 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo hnear2x0 ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2exception25 badI hDeq hP ha hcf hchgLo hcr0x0 hdl hep0 hff hg1c2x2 hh hloss hmcap hnear3x0 hpeq hsc1x1 hsf hwr hyy1 hzd
          · exact step2exception47 badI hDeq hH ha hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap hpe1x0 hpeq hsc1x1 hsf hwr hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step2exception48 badI hDeq hH hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · exact step2exception49 badI hDeq hH hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo hmcap ho hpe1x0 hsf hwr hyd hyy1
        · exact step2exception50 badI hDeq hH hchgLo hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · exact step2exception51 badI hDeq hH hSeq hVeq haway2x0 hchg hdeq hdl hep0 hg1c0x0 hg1c0x1 hlo hm ho hratio hsf hwp
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
      · exact step2exception5 hH hg1c1x0 hnear0x0
      · exact step2exception52 badI hH hSeq hVeq ha haway2x0 hchg hdeq hg1c1x0 hg1c1x2 hlo hnear1x0 hratio hres hzd
      · exact step2exception53 badI hDeq hH hSeq hVeq ha haway2x0 hchg hdeq hff hg1c1x0 hg1c1x2 hh hlo hnear2x0 hratio hres hsf hyd hyy1
      · exact step2exception54 badI hDeq hH hSeq hVeq haway2x0 hchg hdeq hdl hep0 hg1c1x0 hg1c1x2 hm hnear3x0 ho hratio hsf hwp
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
      · exact step2exception16 hH hg1c2x0 hnear0x0
      · exact step2exception55 badI hH hSeq hVeq ha haway2x0 hchgLo hdeq hg1c2x0 hg1c2x2 hlo hnear1x0 hratio hres hzd
      · exact step2exception56 badI hDeq hH hSeq hVeq ha haway2x0 hchgLo hdeq hff hg1c2x0 hg1c2x2 hh hlo hnear2x0 hratio hres hsf hyd hyy1
      · exact step2exception57 badI hDeq hH hSeq hVeq haway2x0 hchgLo hdeq hdl hep0 hg1c2x2 hm hnear3x0 ho hratio hsf hwp


private theorem step2three0 {a h o g1 wp yy zz e2 k loss R fw x sc chg lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hpeq : fw = wp + (R - g1)) (hres : 18 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step2three1 {o g g1 zd wp m zz e2 th k loss R fw x ep chg lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hpeq : fw = wp + (R - g1)) (hsc1x0 : th ≤ 2 * m) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, haway0x0, hchg, hcr0x0, hdl, hep0, hg1c0x0, hg1c0x1, hloss, hmcap, hpeq, hsc1x0, hsc1x1, hsf, hwr, hzd]

private theorem step2three2 {a h o g1 yd wp m yy zz e2 th k R x sc ep chg lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1_0 : 0 ≤ g1) (hg1c0x1 : zz = 0) (hh : 2 ≤ h) (hmcap : m + 4 ≤ 2 * th) (hpe0x1 : ep ≤ a + 2 * R) (hres : 18 ≤ a + zz + 4 * sc) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step2three3 {a h o g1 yd wp m yy zz e2 th k R x sc ep chg lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1_0 : 0 ≤ g1) (hg1c0x1 : zz = 0) (hh : 2 ≤ h) (hmcap : m + 4 ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hres : 18 ≤ a + zz + 4 * sc) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step2three4 {o g g1 zd wp m zz e2 th k loss R fw x ep chg lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hpeq : fw = wp + (R - g1)) (hsc1x0 : th ≤ 2 * m) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, haway0x0, hchg, hcr2x1, hdl, hep0, hg1c0x0, hg1c0x1, hloss, hmcap, hpeq, hsc1x0, hsc1x1, hsf, hwr, hzd]

private theorem step2three5 {a h o g1 zd wp yy zz e2 k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step2three6 {a h o g1 zd P wp m yy zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (hpe0x1 : ep ≤ a + 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step2three7 {a o g g1 zd P wp m zz e2 th k kr R x Vv sc pb chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hlo : -H ≤ 4 * lg) (hmcap : m + 4 ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, ha, haway1x0, hcf, hchg, hdeq, hg1c0x0, hg1c0x1, hlo, hmcap, hmp, hpb0x1, hpe1x0, hratio, hsc1x0, hsf, hwr]

private theorem step2three8 {a h o g g1 zd P wp m zz e2 th k kr R x Vv sc ep pb chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m + 4 ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, ha, haway1x0, hcf, hchg, hdeq, hep0, hg1c0x0, hg1c0x1, hh, hlo, hmcap, hmp, hpb1x1, hpe1x0, hratio, hsc1x0, hsf, hwr]

private theorem step2three9 {a h o g g1 zd P wp m yy zz e2 th k kr R x Vv sc ep pb chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (hmp : g - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step2three10 {a h o g1 zd wp m yy zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 18 ≤ a + zz + 4 * sc) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step2three11 {g1 H : ℤ} (hH : 16 ≤ H) (hg1c1x0 : g1 = H) (hnear0x0 : g1 = 0) : False := by
  linarith only [hH, hg1c1x0, hnear0x0]

private theorem step2three12 {a o g1 zd wp zz e2 k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpeq : fw = wp + (R - g1)) (hres : 18 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hg1c1x0, hg1c1x2, hlo, hloss, hnear1x0, hpeq, hres, hsc0x1, hsf, hzd]

private theorem step2three13 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hres : 18 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hchg, hcr0x0, hdeq, hep0, hg1c1x0, hg1c1x2, hlo, hloss, hnear1x0, hpe0x0, hpeq, hres, hsc1x1, hsf, hwr, hzd]

private theorem step2three14 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 18 ≤ a + zz + 4 * sc) (hrg0x0 : 16 * az ≤ 5 * H) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  rcases (show az ≤ (8) ∨ (9) ≤ az by omega) with split2|split2
  · rcases (show Vv ≤ (0) ∨ (1) ≤ Vv by omega) with split1|split1
    · linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hchg, hcr0x0, hdeq, hg1c1x0, hg1c1x2, hlo, hloss, hpe1x0, hpeq, hratio, hres, hrg0x0, hsc1x1, hsf, hwr, hzd, split2, split1]
    · linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hchg, hcr0x0, hdeq, hg1c1x0, hg1c1x2, hlo, hloss, hpe1x0, hpeq, hratio, hres, hrg0x0, hsc1x1, hsf, hwr, hzd, split2, split1]
  · linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hchg, hcr0x0, hdeq, hg1c1x0, hg1c1x2, hlo, hloss, hpe1x0, hpeq, hratio, hres, hrg0x0, hsc1x1, hsf, hwr, hzd, split2]

private theorem step2three15 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hchg, hcr0x0, hdeq, hg1c1x0, hg1c1x2, hlo, hloss, hmcap, hpe1x0, hpeq, hratio, hrg1x0, hsc1x1, hsf, hwr, hzd]

private theorem step2three16 {a h o g1 yd wp yy zz e2 k loss R fw x sc chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (ha : a = 1) (hchg : 0 ≤ chg) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (hpeq : fw = wp + (R - g1)) (hres : 18 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hSeq, ha, hchg, hff, hg1c1x0, hg1c1x2, hh, hlo, hloss, hnear2x0, hpeq, hres, hsc0x1, hsf, hyd, hyy1]

private theorem step2three17 {a h o g g1 yd zd wp m yy zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 18 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step2three18 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hmcap : m + 4 ≤ 2 * th) (hnear3x0 : H ≤ lg) (hpeq : fw = wp + (R - g1)) (hres : 18 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchg, hcr0x0, hg1c1x0, hg1c1x2, hloss, hm, hmcap, hnear3x0, hpeq, hres, hsc0x1, hsf, hwr, hzd]

private theorem step2three19 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hnear3x0 : H ≤ lg) (hpeq : fw = wp + (R - g1)) (hsc1x0 : th ≤ 2 * m) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hchg, hcr0x0, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hnear3x0, hpeq, hsc1x0, hsc1x1, hsf, hwr, hzd]

private theorem step2three20 {a h o g1 yd wp m yy zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 1) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hlo, hloss, hm, hpeq, hsc0x1, hsf, hyd, hyy1]

private theorem step2three21 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step2three22 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 1) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m + 4 ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hlo, hmcap, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step2three23 {a h o g g1 yd zd wp m yy zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 1) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hlo, hloss, hm, hpeq, hsc0x1, hsf, hyd, hyy1]

private theorem step2three24 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 1) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hlo, hloss, hmcap, hpeq, hsc1x1, hsf, hwr, hyd, hyy1, hzd]

private theorem step2three25 {g1 H : ℤ} (hH : 16 ≤ H) (hg1c2x0 : 2 * H ≤ g1) (hnear0x0 : g1 = 0) : False := by
  linarith only [hH, hg1c2x0, hnear0x0]

private theorem step2three26 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hmcap : m + 4 ≤ 2 * th) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpeq : fw = wp + (R - g1)) (hres : 18 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hVeq, ha, hchgLo, hcr0x0, hdeq, hg1c2x0, hg1c2x2, hlo, hloss, hm, hmcap, hnear1x0, hpeq, hres, hsc0x1, hsf, hwr, hzd]

private theorem step2three27 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpeq : fw = wp + (R - g1)) (hres : 18 ≤ a + zz + 4 * sc) (hsc1x0 : th ≤ 2 * m) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hVeq, ha, hchgLo, hcr0x0, hdeq, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, hnear1x0, hpeq, hres, hsc1x0, hsc1x1, hsf, hwr, hzd]

private theorem step2three28 {a h o g1 yd wp m yy zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 1) (hchgLo : g1 - H ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchgLo, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hlo, hloss, hm, hnear2x0, hpeq, hsc0x1, hsf, hyd, hyy1]

private theorem step2three29 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 1) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, hchgLo, hcr0x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hlo, hloss, hmcap, hnear2x0, hpeq, hsc1x1, hsf, hwr, hyd, hyy1, hzd]

private theorem step2three30 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hmcap : m + 4 ≤ 2 * th) (hnear3x0 : H ≤ lg) (hpeq : fw = wp + (R - g1)) (hres : 18 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchgLo, hcr0x0, hg1c2x2, hloss, hm, hmcap, hnear3x0, hpeq, hres, hsc0x1, hsf, hwr, hzd]

private theorem step2three31 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hnear3x0 : H ≤ lg) (hpeq : fw = wp + (R - g1)) (hsc1x0 : th ≤ 2 * m) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hchgLo, hcr0x0, hdl, hep0, hg1c2x2, hloss, hmcap, hnear3x0, hpeq, hsc1x0, hsc1x1, hsf, hwr, hzd]

private theorem step2three32 {a h o g1 yd wp m yy zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 1) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchgLo, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hlo, hloss, hm, hpeq, hsc0x1, hsf, hyd, hyy1]

private theorem step2three33 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step2three34 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 1) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m + 4 ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, hmcap, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step2three35 {a h o g g1 yd zd wp m yy zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 1) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hlo, hloss, hm, hpeq, hsc0x1, hsf, hyd, hyy1]

private theorem step2three36 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : a = 1) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hlo, hloss, hmcap, hpeq, hsc1x1, hsf, hwr, hyd, hyy1, hzd]

private theorem leaf2_three_int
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
    10 * (g1 - R) ≤ 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 := by
  by_contra! bad
  have badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (-43) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases haway with haway0x0 | haway1x0 | haway2x0
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step2three0 badI hDeq hSeq ha haway0x0 hchg hff hg1c0x0 hg1c0x1 hh hloss hpeq hres hsc0x1 hsf hwp hyy1
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · exact step2three1 badI hDeq haway0x0 hchg hcr0x0 hdl hep0 hg1c0x0 hg1c0x1 hloss hmcap hpeq hsc1x0 hsc1x1 hsf hwr hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step2three2 badI hDeq hSeq ha haway0x0 hchg hcr1x0 hep0 hff hg1_0 hg1c0x1 hh hmcap hpe0x1 hres hsc1x0 hsf hyd hyy1
          · exact step2three3 badI hDeq hSeq ha haway0x0 hchg hcr1x0 hdl hep0 hff hg1_0 hg1c0x1 hh hmcap hpe1x0 hres hsf hyd hyy1
        · exact step2three4 badI hDeq haway0x0 hchg hcr2x1 hdl hep0 hg1c0x0 hg1c0x1 hloss hmcap hpeq hsc1x0 hsc1x1 hsf hwr hzd
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step2three5 badI hDeq hSeq hVeq ha haway1x0 hchg hdeq hff hg1c0x0 hg1c0x1 hh hlo hloss hpeq hratio hsc0x1 hsf hwp hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step2three6 badI hDeq hP hSeq hVeq ha haway1x0 hcf hchg hdeq hep0 hff hg1c0x0 hg1c0x1 hh hlo hm hpe0x1 hratio hsf hyy1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step2three7 badI hDeq hSeq hVeq ha haway1x0 hcf hchg hdeq hg1c0x0 hg1c0x1 hlo hmcap hmp hpb0x1 hpe1x0 hratio hsc1x0 hsf hwr
          · exact step2three8 badI hDeq hSeq hVeq ha haway1x0 hcf hchg hdeq hep0 hg1c0x0 hg1c0x1 hh hlo hmcap hmp hpb1x1 hpe1x0 hratio hsc1x0 hsf hwr
          · exact step2three9 badI hDeq hSeq hVeq ha haway1x0 hcf hchg hdeq hep0 hff hg1c0x0 hg1c0x1 hh hlo hmp hpb2x0 hpb2x1 hpe1x0 hratio hsf hwp hwr hyy1
    · exact step2three10 badI hDeq hSeq hVeq ha haway2x0 hchg hdeq hdl hep0 hff hg1c0x0 hg1c0x1 hh hlo hm hratio hres hsf hwp hyy1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
      · exact step2three11 hH hg1c1x0 hnear0x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2three12 badI hDeq hH hSeq hVeq ha hchg hdeq hg1c1x0 hg1c1x2 hlo hloss hnear1x0 hpeq hres hsc0x1 hsf hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step2three13 badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq hep0 hg1c1x0 hg1c1x2 hlo hloss hnear1x0 hpe0x0 hpeq hres hsc1x1 hsf hwr hzd
          · rcases hrg with hrg0x0 | hrg1x0
            · exact step2three14 badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq hg1c1x0 hg1c1x2 hlo hloss hpe1x0 hpeq hratio hres hrg0x0 hsc1x1 hsf hwr hzd
            · exact step2three15 badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq hg1c1x0 hg1c1x2 hlo hloss hmcap hpe1x0 hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2three16 badI hDeq hH hSeq ha hchg hff hg1c1x0 hg1c1x2 hh hlo hloss hnear2x0 hpeq hres hsc0x1 hsf hyd hyy1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step2three17 badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq hep0 hff hg1c1x0 hg1c1x2 hh hlo hloss hnear2x0 hpe0x0 hpeq hratio hres hsc1x1 hsf hwr hyd hyy1 hzd
          · rcases hrg with hrg0x0 | hrg1x0
            · exact step2three14 badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq hg1c1x0 hg1c1x2 hlo hloss hpe1x0 hpeq hratio hres hrg0x0 hsc1x1 hsf hwr hzd
            · exact step2three15 badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq hg1c1x0 hg1c1x2 hlo hloss hmcap hpe1x0 hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2three18 badI hDeq hSeq ha hchg hcr0x0 hg1c1x0 hg1c1x2 hloss hm hmcap hnear3x0 hpeq hres hsc0x1 hsf hwr hzd
        · exact step2three19 badI hDeq hchg hcr0x0 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hnear3x0 hpeq hsc1x0 hsc1x1 hsf hwr hzd
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step2three20 badI hDeq hH ha hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hlo hloss hm hpeq hsc0x1 hsf hyd hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step2three21 badI hDeq hH hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
        · exact step2three22 badI hDeq hH ha hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hlo hmcap hpe1x0 hsf hwr hyd hyy1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step2three23 badI hDeq hH ha hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x2 hh hlo hloss hm hpeq hsc0x1 hsf hyd hyy1
      · exact step2three24 badI hDeq hH ha hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x2 hh hlo hloss hmcap hpeq hsc1x1 hsf hwr hyd hyy1 hzd
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
      · exact step2three25 hH hg1c2x0 hnear0x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2three26 badI hDeq hH hVeq ha hchgLo hcr0x0 hdeq hg1c2x0 hg1c2x2 hlo hloss hm hmcap hnear1x0 hpeq hres hsc0x1 hsf hwr hzd
        · exact step2three27 badI hDeq hH hVeq ha hchgLo hcr0x0 hdeq hg1c2x0 hg1c2x2 hlo hloss hmcap hnear1x0 hpeq hres hsc1x0 hsc1x1 hsf hwr hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2three28 badI hDeq hH ha hchgLo hdl hep0 hff hg1c2x0 hg1c2x2 hh hlo hloss hm hnear2x0 hpeq hsc0x1 hsf hyd hyy1
        · exact step2three29 badI hDeq hH ha hchgLo hcr0x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hlo hloss hmcap hnear2x0 hpeq hsc1x1 hsf hwr hyd hyy1 hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2three30 badI hDeq hSeq ha hchgLo hcr0x0 hg1c2x2 hloss hm hmcap hnear3x0 hpeq hres hsc0x1 hsf hwr hzd
        · exact step2three31 badI hDeq hchgLo hcr0x0 hdl hep0 hg1c2x2 hloss hmcap hnear3x0 hpeq hsc1x0 hsc1x1 hsf hwr hzd
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step2three32 badI hDeq hH ha hchgLo hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hlo hloss hm hpeq hsc0x1 hsf hyd hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step2three33 badI hDeq hH hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
        · exact step2three34 badI hDeq hH ha hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo hmcap hpe1x0 hsf hwr hyd hyy1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step2three35 badI hDeq hH ha hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x2 hh hlo hloss hm hpeq hsc0x1 hsf hyd hyy1
      · exact step2three36 badI hDeq hH ha hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x2 hh hlo hloss hmcap hpeq hsc1x1 hsf hwr hyd hyy1 hzd


private theorem step2one0 {a h o g1 P wp m yy zz e2 k loss R fw x ep chg lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step2one1 {a h o g1 P wp m yy zz e2 k R x ep chg lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hm : 0 ≤ m) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsf : o = 2 * e2 + zz) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step2one2 {a h o g g1 P wp m yy zz e2 th k R x ep chg lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hmcap : m ≤ 2 * th) (ho : -1 ≤ o) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step2one3 {g1 H : ℤ} (hH : 16 ≤ H) (hg1c1x0 : g1 = H) (hnear0x0 : g1 = 0) : False := by
  linarith only [hH, hg1c1x0, hnear0x0]

private theorem step2one4 {a o g1 zd wp zz e2 k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpeq : fw = wp + (R - g1)) (hres : -10 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway0x0, hchg, hdeq, hg1c1x0, hg1c1x2, hloss, hnear1x0, hpeq, hres, hsc0x1, hsf, hzd]

private theorem step2one5 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hres : -10 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway0x0, hchg, hcr0x0, hdeq, hep0, hg1c1x0, hg1c1x2, hloss, hnear1x0, hpe0x0, hpeq, hres, hsc1x1, hsf, hwr, hzd]

private theorem step2one6 {a o g g1 zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, haway0x0, hchg, hcr0x0, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hpe1x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step2one7 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (ho : -1 ≤ o) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step2one8 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hmcap : m ≤ 2 * th) (ho : -1 ≤ o) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step2one9 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr2x0, hcr2x1, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step2one10 {o g1 yd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hm, hnear2x0, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step2one11 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : -1 ≤ o) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr0x0, hdl, hep0, hg1c1x0, hg1c1x1, hg1c1x2, hloss, hnear2x0, ho, hpe0x0, hpeq, hsc1x1, hsf, hwr, hyd]

private theorem step2one12 {a h o g1 P wp yy zz e2 k loss R fw x sc chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hnear3x0 : H ≤ lg) (hpeq : fw = wp + (R - g1)) (hres : -10 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step2one13 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear3x0 : H ≤ lg) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  rcases (show wp ≤ (0) ∨ (1) ≤ wp by omega) with split1|split1
  · linarith only [badI, hDeq, hP, hcf, hchg, hcr0x0, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hnear3x0, ho, hpeq, hsc1x1, hsf, hwr, hzd, split1]
  · linarith only [badI, hDeq, hP, hcf, hchg, hcr0x0, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hnear3x0, ho, hpeq, hsc1x1, hsf, hwr, hzd, split1]

private theorem step2one14 {g1 H : ℤ} (hH : 16 ≤ H) (hg1c2x0 : 2 * H ≤ g1) (hnear0x0 : g1 = 0) : False := by
  linarith only [hH, hg1c2x0, hnear0x0]

private theorem step2one15 {a o g1 zd P wp zz e2 k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdeq : k = 2 * kr) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hres : -10 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, hVeq, ha, haway0x0, hcf, hchgLo, hdeq, hg1c2x0, hg1c2x2, hloss, hnear1x0, ho, hpeq, hres, hsc0x1, hsf, hzd]

private theorem step2one16 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hres : -10 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, hVeq, ha, haway0x0, hcf, hchgLo, hcr0x0, hdeq, hg1c2x0, hg1c2x2, hloss, hmcap, hnear1x0, ho, hpeq, hres, hsc1x1, hsf, hwr, hzd]

private theorem step2one17 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (ho : -1 ≤ o) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step2one18 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hmcap : m ≤ 2 * th) (ho : -1 ≤ o) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step2one19 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step2one20 {o g1 yd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hm, hnear2x0, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step2one21 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hnear2x0, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step2one22 {a h o g1 P wp yy zz e2 k loss R fw x sc chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hff : a + h = 2 * o + yy) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hnear3x0 : H ≤ lg) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hres : -10 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step2one23 {o g g1 zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear3x0 : H ≤ lg) (hpeq : fw = wp + (R - g1)) (hsc1x0 : th ≤ 2 * m) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step2one24 {a h o g1 zd P wp yy zz e2 k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step2one25 {a h o g g1 zd wp m yy zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, haway1x0, hchg, hcr0x0, hdeq, hep0, hff, hg, hg1c0x0, hg1c0x1, hh, hlo, hloss, hmcap, hpe0x1, hpeq, hratio, hsc1x1, hsf, hwr, hyy1, hzd]

private theorem step2one26 {a h o g g1 zd wp m yy zz e2 th k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, haway1x0, hchg, hcr0x0, hdeq, hff, hg, hg1c0x0, hg1c0x1, hh, hlo, hloss, hmcap, hpe1x0, hpeq, hratio, hsc1x1, hsf, hwr, hyy1, hzd]

private theorem step2one27 {a h o g1 zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (ho : -1 ≤ o) (hpe0x0 : ep ≤ th - m) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step2one28 {a o g g1 zd P wp m zz e2 th k kr R x Vv sc pb chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  omega

private theorem step2one29 {a h o g g1 zd P wp m yy zz e2 th k kr R x Vv sc ep pb chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (hmp : g - 1 - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step2one30 {a h o g g1 zd P wp m yy zz e2 th k kr R x Vv sc ep pb chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hmp : g - 1 - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h - 1) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpe1x0 : th - m - 1 - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step2one31 {a h o g g1 zd wp m yy zz e2 th k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hcr2x1 : g + zd ≤ wp) (hdeq : k = 2 * kr) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, haway1x0, hchg, hcr2x1, hdeq, hff, hg, hg1c0x0, hg1c0x1, hh, hlo, hloss, hmcap, hpe1x0, hpeq, hratio, hsc1x1, hsf, hwr, hyy1, hzd]

private theorem step2one32 {a o g1 zd wp zz e2 k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpeq : fw = wp + (R - g1)) (hres : -10 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hg1c1x0, hg1c1x2, hlo, hloss, hnear1x0, hpeq, hres, hsc0x1, hsf, hzd]

private theorem step2one33 {a h o g1 yd zd wp yy zz e2 k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -10 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hVeq, ha, haway1x0, hchg, hdeq, hff, hg1c1x0, hg1c1x2, hh, hlo, hloss, hnear2x0, hpeq, hratio, hres, hsc0x1, hsf, hyd, hyy1]

private theorem step2one34 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hchg, hcr0x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hlo, hloss, hnear1x0, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step2one35 {a h o g g1 yd zd wp m yy zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway1x0, hchg, hcr0x0, hdeq, hep0, hff, hg1c1x0, hg1c1x2, hh, hlo, hloss, hnear2x0, hpe0x0, hpeq, hratio, hsc1x1, hsf, hwr, hyd, hyy1, hzd]

private theorem step2one36 {a h o g1 yd wp m yy zz e2 k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hlo, hm, hpe0x1, hsf, hyd, hyy1]

private theorem step2one37 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hlo, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step2one38 {a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -10 ≤ a + zz + 4 * sc) (hrg0x0 : 16 * az ≤ 5 * H) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) (hh : -1 ≤ h) (ho : -1 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1) (hyd : 0 ≤ yd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th) (hff : a + h = 2 * o + yy) (hdl : 2 * ep - 2 ≤ k) (hmp : g - 1 - R - pb ≤ P) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hyy0 : 0 ≤ yy) (hyy1 : yy ≤ 1) (hep0 : 0 ≤ 2 * ep - m) (hep1 : 2 * ep - m ≤ 1) (hsc1x0 : th ≤ 2 * m) (hcr0x1 : g + zd ≤ g1 + yd) (hg1c1x1 : zd = 0) : False := by
  have ha1 : a<2 := by linarith
  have ha2 : sc < -1 := by linarith
  have haq : a≤1 := by clear badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq hg1c1x0 hg1c1x2 hlo hloss hpe1x0 hpeq hratio hres hrg0x0 hsc1x1 hsf hwr hzd hh ho hg hg1_0 hyd hP hwp hm hmcap hff hdl hmp hcf hchgLo hyy0 hyy1 hep0 hep1 hsc1x0 hcr0x1 hg1c1x1; omega
  have hsc : sc = -2 ∨ sc = -3 := by clear badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq hg1c1x0 hlo hloss hpe1x0 hpeq hratio hrg0x0 hsc1x1 hsf hwr hzd hh ho hg hg1_0 hyd hP hwp hm hmcap hff hdl hmp hcf hchgLo hyy0 hyy1 hep0 hep1 hsc1x0 hcr0x1 hg1c1x1; omega
  rcases hsc with hs|hs
  · have hl : -2 < k+2*R-2*x := by linarith
    have hu : k+2*R-2*x < 0 := by linarith
    clear badI hDeq hH hSeq hVeq ha hchg hcr0x0 hg1c1x0 hg1c1x2 hlo hloss hpe1x0 hpeq hratio hres hrg0x0 hsc1x1 hsf hwr hzd hh ho hg hg1_0 hyd hP hwp hm hmcap hff hdl hmp hcf hchgLo hyy0 hyy1 hep0 hep1 hsc1x0 hcr0x1 hg1c1x1; omega
  · have he : k+2*R-2*x = -3 := by linarith
    clear badI hDeq hH hSeq hVeq ha hchg hcr0x0 hg1c1x0 hg1c1x2 hlo hloss hpe1x0 hpeq hratio hres hrg0x0 hsc1x1 hsf hwr hzd hh ho hg hg1_0 hyd hP hwp hm hmcap hff hdl hmp hcf hchgLo hyy0 hyy1 hep0 hep1 hsc1x0 hcr0x1 hg1c1x1; omega

private theorem step2one39 {H az : ℤ} (hH : 16 ≤ H) (heven0x0 : 16 * az ≤ 5 * H) (hrg1x0 : 6 * H ≤ 16 * az) : False := by
  linarith only [hH, heven0x0, hrg1x0]

private theorem step2one40 {o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (heven1x0 : 7 * H ≤ 16 * az) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, hchg, hcr0x0, hdeq, hdl, hep0, heven1x0, hg1c1x0, hg1c1x2, hlo, hloss, hmcap, hpeq, hratio, hsc1x1, hsf, hwr, hzd]

private theorem step2one41 {a o g g1 zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (heven2x0 : 0 ≤ lg) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, hchg, hcr0x0, hdl, hep0, heven2x0, hg1c1x0, hg1c1x2, hloss, hmcap, hpe1x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step2one42 {a h o g1 yd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hlo, hm, hmcap, hpe1x0, hsf, hyd, hyy1]

private theorem step2one43 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (ho : -1 ≤ o) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hlo, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step2one44 {a o g1 zd P wp zz e2 k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdeq : k = 2 * kr) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hres : -10 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, hVeq, ha, hcf, hchgLo, hdeq, hg1c2x0, hg1c2x2, hlo, hloss, hnear1x0, ho, hpeq, hres, hsc0x1, hsf, hzd]

private theorem step2one45 {o g1 yd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hm, hnear2x0, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step2one46 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hres : -10 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, hVeq, ha, hcf, hchgLo, hcr0x0, hdeq, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, hnear1x0, ho, hpeq, hres, hsc1x1, hsf, hwr, hzd]

private theorem step2one47 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchgLo, hcr0x0, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, hnear2x0, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step2one48 {a o g g1 zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, hpe1x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step2one49 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (ho : -1 ≤ o) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step2one50 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (ho : -1 ≤ o) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step2one51 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step2one52 {o g1 zd P wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (ho : -1 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hH, hP, hSeq, hVeq, haway2x0, hcf, hchg, hdeq, hdl, hep0, hg1c0x0, hg1c0x1, hlo, hm, ho, hratio, hsf]

private theorem step2one53 {a g1 zd zz k kr R x Vv sc chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -10 ≤ a + zz + 4 * sc) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hH, hSeq, hVeq, ha, haway2x0, hchg, hdeq, hg1c1x0, hg1c1x2, hlo, hnear1x0, hratio, hres, hzd]

private theorem step2one54 {a h o g1 yd zd wp yy zz e2 k kr R x Vv sc chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -10 ≤ a + zz + 4 * sc) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway2x0, hchg, hdeq, hff, hg1c1x0, hg1c1x2, hh, hlo, hnear2x0, hratio, hres, hsf, hyd, hyy1]

private theorem step2one55 {o g1 zd wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hm : 0 ≤ m) (hnear3x0 : H ≤ lg) (ho : -1 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway2x0, hchg, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hm, hnear3x0, ho, hratio, hsf, hwp]

private theorem step2one56 {a g1 zd zz k kr R x Vv sc chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchgLo : g1 - H ≤ chg) (hdeq : k = 2 * kr) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -10 ≤ a + zz + 4 * sc) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hH, hSeq, hVeq, ha, haway2x0, hchgLo, hdeq, hg1c2x0, hg1c2x2, hlo, hnear1x0, hratio, hres, hzd]

private theorem step2one57 {a h o g1 yd zd wp yy zz e2 k kr R x Vv sc chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchgLo : g1 - H ≤ chg) (hdeq : k = 2 * kr) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -10 ≤ a + zz + 4 * sc) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway2x0, hchgLo, hdeq, hff, hg1c2x0, hg1c2x2, hh, hlo, hnear2x0, hratio, hres, hsf, hyd, hyy1]

private theorem step2one58 {o g1 zd wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchgLo : g1 - H ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x2 : zz = 1) (hm : 0 ≤ m) (hnear3x0 : H ≤ lg) (ho : -1 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway2x0, hchgLo, hdeq, hdl, hep0, hg1c2x2, hm, hnear3x0, ho, hratio, hsf, hwp]

private theorem leaf2_one_int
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
    10 * (g1 - R) ≤ 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 := by
  by_contra! bad
  have badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (23) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; omega
  rcases haway with haway0x0 | haway1x0 | haway2x0
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step2one0 badI hDeq hP ha haway0x0 hcf hchg hdl hep0 hff hg1c0x0 hg1c0x1 hh hloss hm hpeq hsc0x1 hsf hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step2one1 badI hDeq hP ha haway0x0 hcf hchg hdl hep0 hff hg1c0x0 hg1c0x1 hh hm hpe0x1 hsf hyy1
        · exact step2one2 badI hDeq hP haway0x0 hcf hchg hdl hep0 hff hg hg1c0x0 hg1c0x1 hh hmcap ho hpe1x0 hsf hwr hyy1
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
      · exact step2one3 hH hg1c1x0 hnear0x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2one4 badI hDeq hH hSeq hVeq ha haway0x0 hchg hdeq hg1c1x0 hg1c1x2 hloss hnear1x0 hpeq hres hsc0x1 hsf hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2one5 badI hDeq hH hSeq hVeq ha haway0x0 hchg hcr0x0 hdeq hep0 hg1c1x0 hg1c1x2 hloss hnear1x0 hpe0x0 hpeq hres hsc1x1 hsf hwr hzd
            · exact step2one6 badI hDeq hH ha haway0x0 hchg hcr0x0 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hpe1x0 hpeq hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2one7 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2one8 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step2one9 badI hDeq hH haway0x0 hchg hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2one10 badI hDeq hH haway0x0 hchg hdl hep0 hg1c1x0 hg1c1x2 hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2one11 badI hDeq hH haway0x0 hchg hcr0x0 hdl hep0 hg1c1x0 hg1c1x1 hg1c1x2 hloss hnear2x0 ho hpe0x0 hpeq hsc1x1 hsf hwr hyd
            · exact step2one6 badI hDeq hH ha haway0x0 hchg hcr0x0 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hpe1x0 hpeq hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2one7 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2one8 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step2one9 badI hDeq hH haway0x0 hchg hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2one12 badI hDeq hP hSeq ha hcf hchg hff hg1c1x0 hg1c1x2 hh hloss hnear3x0 hpeq hres hsc0x1 hsf hyy1
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step2one13 badI hDeq hP hcf hchg hcr0x0 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hnear3x0 ho hpeq hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2one7 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2one8 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step2one9 badI hDeq hH haway0x0 hchg hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
      · exact step2one14 hH hg1c2x0 hnear0x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2one15 badI hDeq hH hP hVeq ha haway0x0 hcf hchgLo hdeq hg1c2x0 hg1c2x2 hloss hnear1x0 ho hpeq hres hsc0x1 hsf hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step2one16 badI hDeq hH hP hVeq ha haway0x0 hcf hchgLo hcr0x0 hdeq hg1c2x0 hg1c2x2 hloss hmcap hnear1x0 ho hpeq hres hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2one17 badI hDeq hH haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2one18 badI hDeq hH haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step2one19 badI hDeq hH haway0x0 hchgLo hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2one20 badI hDeq hH haway0x0 hchgLo hdl hep0 hg1c2x0 hg1c2x2 hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step2one21 badI hDeq hH haway0x0 hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hnear2x0 ho hpeq hsc1x1 hsf hwr hyd hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2one17 badI hDeq hH haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2one18 badI hDeq hH haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step2one19 badI hDeq hH haway0x0 hchgLo hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2one22 badI hDeq hP hSeq hcf hchgLo hff hg1c2x2 hh hloss hnear3x0 ho hpeq hres hsc0x1 hsf hyy1
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step2one23 badI hDeq hchgLo hcr0x0 hdl hep0 hg1c2x2 hloss hmcap hnear3x0 hpeq hsc1x0 hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2one17 badI hDeq hH haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2one18 badI hDeq hH haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step2one19 badI hDeq hH haway0x0 hchgLo hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step2one24 badI hDeq hP hSeq hVeq ha haway1x0 hcf hchg hdeq hff hg1c0x0 hg1c0x1 hh hlo hloss hpeq hratio hsc0x1 hsf hyy1
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step2one25 badI hDeq hSeq hVeq haway1x0 hchg hcr0x0 hdeq hep0 hff hg hg1c0x0 hg1c0x1 hh hlo hloss hmcap hpe0x1 hpeq hratio hsc1x1 hsf hwr hyy1 hzd
          · exact step2one26 badI hDeq hSeq hVeq haway1x0 hchg hcr0x0 hdeq hff hg hg1c0x0 hg1c0x1 hh hlo hloss hmcap hpe1x0 hpeq hratio hsc1x1 hsf hwr hyy1 hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step2one27 badI hDeq hP hSeq hVeq haway1x0 hcf hchg hdeq hep0 hff hg1c0x0 hg1c0x1 hh hlo hloss ho hpe0x0 hpe0x1 hpeq hratio hsc1x1 hsf hyy1
          · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
            · exact step2one28 badI hDeq hSeq hVeq ha haway1x0 hcf hchg hdeq hg1c0x0 hg1c0x1 hlo hm hmcap hmp hpb0x1 hpe1x0 hratio hsf hwr
            · exact step2one29 badI hDeq hP hSeq hVeq ha haway1x0 hcf hchg hdeq hep0 hff hg1c0x0 hg1c0x1 hh hlo hm hmp hpb1x1 hratio hsf hwr hyy1
            · exact step2one30 badI hDeq hP hSeq hVeq ha haway1x0 hcf hchg hdeq hep0 hff hg1c0x0 hg1c0x1 hh hlo hmp hpb2x0 hpb2x1 hpe1x0 hratio hsf hwr hyy1
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step2one27 badI hDeq hP hSeq hVeq haway1x0 hcf hchg hdeq hep0 hff hg1c0x0 hg1c0x1 hh hlo hloss ho hpe0x0 hpe0x1 hpeq hratio hsc1x1 hsf hyy1
          · exact step2one31 badI hDeq hSeq hVeq haway1x0 hchg hcr2x1 hdeq hff hg hg1c0x0 hg1c0x1 hh hlo hloss hmcap hpe1x0 hpeq hratio hsc1x1 hsf hwr hyy1 hzd
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
        · exact step2one3 hH hg1c1x0 hnear0x0
        · exact step2one32 badI hDeq hH hSeq hVeq ha hchg hdeq hg1c1x0 hg1c1x2 hlo hloss hnear1x0 hpeq hres hsc0x1 hsf hzd
        · exact step2one33 badI hDeq hH hVeq ha haway1x0 hchg hdeq hff hg1c1x0 hg1c1x2 hh hlo hloss hnear2x0 hpeq hratio hres hsc0x1 hsf hyd hyy1
        · exact step2one12 badI hDeq hP hSeq ha hcf hchg hff hg1c1x0 hg1c1x2 hh hloss hnear3x0 hpeq hres hsc0x1 hsf hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
            · exact step2one3 hH hg1c1x0 hnear0x0
            · exact step2one34 badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hlo hloss hnear1x0 hpe0x0 hpeq hsc1x1 hsf hwr hzd
            · exact step2one35 badI hDeq hH hSeq hVeq ha haway1x0 hchg hcr0x0 hdeq hep0 hff hg1c1x0 hg1c1x2 hh hlo hloss hnear2x0 hpe0x0 hpeq hratio hsc1x1 hsf hwr hyd hyy1 hzd
            · exact step2one13 badI hDeq hP hcf hchg hcr0x0 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hnear3x0 ho hpeq hsc1x1 hsf hwr hzd
          · exact step2one36 badI hDeq hH ha hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hlo hm hpe0x1 hsf hyd hyy1
          · exact step2one37 badI hDeq hH ha hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hlo hpe0x1 hsc1x0 hsf hwr hyd hyy1
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · rcases hrg with hrg0x0 | hrg1x0
            · exact step2one38 badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq hg1c1x0 hg1c1x2 hlo hloss hpe1x0 hpeq hratio hres hrg0x0 hsc1x1 hsf hwr hzd hh ho hg hg1_0 hyd hP hwp hm hmcap hff hdl hmp hcf hchgLo hyy0 hyy1 hep0 hep1 hsc1x0 hcr0x1 hg1c1x1
            · rcases heven with heven0x0 | heven1x0 | heven2x0
              · exact step2one39 hH heven0x0 hrg1x0
              · exact step2one40 badI hDeq hH hSeq hVeq hchg hcr0x0 hdeq hdl hep0 heven1x0 hg1c1x0 hg1c1x2 hlo hloss hmcap hpeq hratio hsc1x1 hsf hwr hzd
              · exact step2one41 badI hDeq hH ha hchg hcr0x0 hdl hep0 heven2x0 hg1c1x0 hg1c1x2 hloss hmcap hpe1x0 hpeq hsc1x1 hsf hwr hzd
          · exact step2one42 badI hDeq hH ha hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hlo hm hmcap hpe1x0 hsf hyd hyy1
          · exact step2one43 badI hDeq hH hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hlo hmcap ho hpe1x0 hsf hwr hyd hyy1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
        · exact step2one14 hH hg1c2x0 hnear0x0
        · exact step2one44 badI hDeq hH hP hVeq ha hcf hchgLo hdeq hg1c2x0 hg1c2x2 hlo hloss hnear1x0 ho hpeq hres hsc0x1 hsf hzd
        · exact step2one45 badI hDeq hH hchgLo hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
        · exact step2one22 badI hDeq hP hSeq hcf hchgLo hff hg1c2x2 hh hloss hnear3x0 ho hpeq hres hsc0x1 hsf hyy1
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
            · exact step2one14 hH hg1c2x0 hnear0x0
            · exact step2one46 badI hDeq hH hP hVeq ha hcf hchgLo hcr0x0 hdeq hg1c2x0 hg1c2x2 hlo hloss hmcap hnear1x0 ho hpeq hres hsc1x1 hsf hwr hzd
            · exact step2one47 badI hDeq hH ha hchgLo hcr0x0 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo hnear2x0 hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2one23 badI hDeq hchgLo hcr0x0 hdl hep0 hg1c2x2 hloss hmcap hnear3x0 hpeq hsc1x0 hsc1x1 hsf hwr hzd
          · exact step2one48 badI hDeq hH ha hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap hpe1x0 hpeq hsc1x1 hsf hwr hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step2one49 badI hDeq hH hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · exact step2one50 badI hDeq hH hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo hmcap ho hpe1x0 hsf hwr hyd hyy1
        · exact step2one51 badI hDeq hH hchgLo hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · exact step2one52 badI hDeq hH hP hSeq hVeq haway2x0 hcf hchg hdeq hdl hep0 hg1c0x0 hg1c0x1 hlo hm ho hratio hsf
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
      · exact step2one3 hH hg1c1x0 hnear0x0
      · exact step2one53 badI hH hSeq hVeq ha haway2x0 hchg hdeq hg1c1x0 hg1c1x2 hlo hnear1x0 hratio hres hzd
      · exact step2one54 badI hDeq hH hSeq hVeq ha haway2x0 hchg hdeq hff hg1c1x0 hg1c1x2 hh hlo hnear2x0 hratio hres hsf hyd hyy1
      · exact step2one55 badI hDeq hH hSeq hVeq haway2x0 hchg hdeq hdl hep0 hg1c1x0 hg1c1x2 hm hnear3x0 ho hratio hsf hwp
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
      · exact step2one14 hH hg1c2x0 hnear0x0
      · exact step2one56 badI hH hSeq hVeq ha haway2x0 hchgLo hdeq hg1c2x0 hg1c2x2 hlo hnear1x0 hratio hres hzd
      · exact step2one57 badI hDeq hH hSeq hVeq ha haway2x0 hchgLo hdeq hff hg1c2x0 hg1c2x2 hh hlo hnear2x0 hratio hres hsf hyd hyy1
      · exact step2one58 badI hDeq hH hSeq hVeq haway2x0 hchgLo hdeq hdl hep0 hg1c2x2 hm hnear3x0 ho hratio hsf hwp


private theorem step2zero0 {o g1 P wp m zz e2 k loss R fw x ep chg lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hdl, hep0, hg1c0x0, hg1c0x1, hloss, hm, ho, hpeq, hsc0x1, hsf]

private theorem step2zero1 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hcr0x0, hdl, hep0, hg1c0x0, hg1c0x1, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step2zero2 {a h o g1 wp m yy zz e2 k R x ep chg lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hm : 0 ≤ m) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, ha, haway0x0, hchg, hdl, hep0, hff, hg1c0x0, hg1c0x1, hh, hm, hpe0x1, hsf, hwp, hyy1]

private theorem step2zero3 {a h o g g1 wp m yy zz e2 th k R x ep chg lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, ha, haway0x0, hchg, hdl, hep0, hff, hg, hg1c0x0, hg1c0x1, hh, hmcap, hpe1x0, hsf, hwp, hwr, hyy1]

private theorem step2zero4 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hP, haway0x0, hcf, hchg, hcr2x1, hdl, hep0, hg1c0x0, hg1c0x1, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step2zero5 {g1 H : ℤ} (hH : 16 ≤ H) (hg1c1x0 : g1 = H) (hnear0x0 : g1 = 0) : False := by
  linarith only [hH, hg1c1x0, hnear0x0]

private theorem step2zero6 {a o g1 zd wp zz e2 k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpeq : fw = wp + (R - g1)) (hres : -11 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway0x0, hchg, hdeq, hg1c1x0, hg1c1x2, hloss, hnear1x0, hpeq, hres, hsc0x1, hsf, hzd]

private theorem step2zero7 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hres : -11 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway0x0, hchg, hcr0x0, hdeq, hep0, hg1c1x0, hg1c1x2, hloss, hnear1x0, hpe0x0, hpeq, hres, hsc1x1, hsf, hwr, hzd]

private theorem step2zero8 {a o g g1 zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, haway0x0, hchg, hcr0x0, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hpe1x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step2zero9 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (ho : -1 ≤ o) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step2zero10 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hmcap : m ≤ 2 * th) (ho : -1 ≤ o) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step2zero11 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr2x0, hcr2x1, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step2zero12 {o g1 yd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hm, hnear2x0, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step2zero13 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : -1 ≤ o) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchg, hcr0x0, hdl, hep0, hg1c1x0, hg1c1x1, hg1c1x2, hloss, hnear2x0, ho, hpe0x0, hpeq, hsc1x1, hsf, hwr, hyd]

private theorem step2zero14 {o g1 P wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear3x0 : H ≤ lg) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, hcf, hchg, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hm, hnear3x0, ho, hpeq, hsc0x1, hsf]

private theorem step2zero15 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear3x0 : H ≤ lg) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hP, hcf, hchg, hcr0x0, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hnear3x0, ho, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step2zero16 {g1 H : ℤ} (hH : 16 ≤ H) (hg1c2x0 : 2 * H ≤ g1) (hnear0x0 : g1 = 0) : False := by
  linarith only [hH, hg1c2x0, hnear0x0]

private theorem step2zero17 {a o g1 zd P wp zz e2 k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdeq : k = 2 * kr) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hres : -11 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, hVeq, ha, haway0x0, hcf, hchgLo, hdeq, hg1c2x0, hg1c2x2, hloss, hnear1x0, ho, hpeq, hres, hsc0x1, hsf, hzd]

private theorem step2zero18 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg : 0 ≤ g) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hres : -11 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hVeq, ha, haway0x0, hchgLo, hcr0x0, hdeq, hg, hg1c2x0, hg1c2x2, hloss, hmcap, hnear1x0, ho, hpeq, hres, hsc1x1, hsf, hwr, hzd]

private theorem step2zero19 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (ho : -1 ≤ o) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step2zero20 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hmcap : m ≤ 2 * th) (ho : -1 ≤ o) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step2zero21 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step2zero22 {o g1 yd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hm, hnear2x0, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step2zero23 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (haway0x0 : 0 ≤ lg) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, haway0x0, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hnear2x0, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step2zero24 {o g1 P wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear3x0 : H ≤ lg) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, hcf, hchgLo, hdl, hep0, hg1c2x2, hloss, hm, hnear3x0, ho, hpeq, hsc0x1, hsf]

private theorem step2zero25 {o g g1 zd P wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear3x0 : H ≤ lg) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hP, hcf, hchgLo, hcr0x0, hdl, hep0, hg1c2x2, hloss, hmcap, hnear3x0, ho, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step2zero26 {a h o g1 zd P wp yy zz e2 k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hP, hSeq, hVeq, ha, haway1x0, hcf, hchg, hdeq, hff, hg1c0x0, hg1c0x1, hh, hlo, hloss, hpeq, hratio, hsc0x1, hsf, hyy1]

private theorem step2zero27 {a h o g1 zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hpe0x0 : ep ≤ th - m) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hP, hSeq, hVeq, ha, haway1x0, hcf, hchg, hdeq, hep0, hff, hg1c0x0, hg1c0x1, hh, hlo, hloss, hpe0x0, hpe0x1, hpeq, hratio, hsc1x1, hsf, hyy1]

private theorem step2zero28 {a o g g1 zd P wp m zz e2 th k kr R x Vv sc pb chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, ha, haway1x0, hcf, hchg, hdeq, hg1c0x0, hg1c0x1, hlo, hm, hmcap, hmp, hpb0x1, hpe1x0, hratio, hsf, hwr]

private theorem step2zero29 {a h o g g1 zd P wp m yy zz e2 th k kr R x Vv sc ep pb chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hP, hSeq, hVeq, ha, haway1x0, hcf, hchg, hdeq, hep0, hff, hg1c0x0, hg1c0x1, hh, hlo, hmcap, hmp, hpb1x1, hpe1x0, hratio, hsf, hwr, hyy1]

private theorem step2zero30 {h o g g1 zd P wp m zz e2 th k kr R x Vv sc ep pb chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (hmp : g - 1 - R - pb ≤ P) (ho : -1 ≤ o) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hP, hSeq, hVeq, haway1x0, hcf, hchg, hdeq, hep0, hg1c0x0, hg1c0x1, hh, hlo, hm, hmp, ho, hpb2x1, hratio, hsf, hwr]

private theorem step2zero31 {a o g1 zd wp m zz e2 k kr loss R fw x Vv sc ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hlo, hloss, hm, hnear1x0, hpeq, hsc0x1, hsf, hzd]

private theorem step2zero32 {a h o g1 yd zd wp yy zz e2 k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway1x0 : H ≤ 4 * (4 * az - zd)) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -11 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hVeq, ha, haway1x0, hchg, hdeq, hff, hg1c1x0, hg1c1x2, hh, hlo, hloss, hnear2x0, hpeq, hratio, hres, hsc0x1, hsf, hyd, hyy1]

private theorem step2zero33 {o g1 yd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr1x0, hdl, hep0, hg1c1x0, hg1c1x2, hlo, hloss, hm, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step2zero34 {o g g1 yd zd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr2x0, hcr2x1, hdl, hep0, hg1c1x0, hg1c1x2, hlo, hloss, hm, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step2zero35 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hres : -11 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hchg, hcr0x0, hdeq, hep0, hg1c1x0, hg1c1x2, hlo, hloss, hnear1x0, hpe0x0, hpeq, hres, hsc1x1, hsf, hwr, hzd]

private theorem step2zero36 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : -1 ≤ o) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr0x0, hdl, hep0, hg1c1x0, hg1c1x1, hg1c1x2, hlo, hloss, hnear2x0, ho, hpe0x0, hpeq, hsc1x1, hsf, hwr, hyd]

private theorem step2zero37 {a h o g1 yd wp m yy zz e2 k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hlo, hm, hpe0x1, hsf, hyd, hyy1]

private theorem step2zero38 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hlo, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step2zero39 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1_0 : 0 ≤ g1) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg0x0 : 16 * az ≤ 5 * H) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  have hx : x-az<1 := by linarith
  have hy : -1<x-az := by linarith
  have he : az=x := by clear badI hDeq hSeq hVeq ha hchg hcr0x0 hdeq hdl hep0 hg1_0 hg1c1x0 hg1c1x2 hlo hloss hpe1x0 hpeq hratio hrg0x0 hsc1x1 hsf hwr hzd; omega
  have ha1 : a<1 := by linarith
  have a0 : a=0 := by clear badI hDeq hSeq hVeq hchg hcr0x0 hdeq hdl hep0 hg1_0 hg1c1x0 hg1c1x2 hlo hloss hpe1x0 hpeq hratio hrg0x0 hsc1x1 hsf hwr hzd; omega
  have hg : 4*lg+H<1 := by linarith
  have hg0 : 4*lg+H=0 := by clear badI hDeq hSeq hVeq ha hchg hcr0x0 hdeq hdl hep0 hg1_0 hg1c1x0 hg1c1x2 hloss hpe1x0 hpeq hratio hrg0x0 hsc1x1 hsf hwr hzd; omega
  have hm1 : 1<m-k := by linarith
  have hm2 : m-k=2 := by clear badI hDeq hSeq hVeq ha hchg hcr0x0 hdeq hg1_0 hg1c1x0 hg1c1x2 hlo hloss hpe1x0 hpeq hratio hrg0x0 hsc1x1 hsf hwr hzd; omega
  have hs1 : -4<sc := by linarith
  have hs2 : sc< -2 := by linarith
  have hs : sc= -3 := by clear badI hDeq hSeq hVeq ha hchg hcr0x0 hdeq hdl hep0 hg1_0 hg1c1x0 hg1c1x2 hlo hloss hpe1x0 hpeq hratio hrg0x0 hsc1x1 hsf hwr hzd; omega
  have ht1 : 20*x-7*H< -15 := by linarith
  have ht2 : -16≤20*x-7*H := by linarith
  have ht : 20*x-7*H= -16 := by clear badI hDeq hSeq hVeq ha hchg hcr0x0 hdeq hdl hep0 hg1_0 hg1c1x0 hg1c1x2 hlo hloss hpe1x0 hpeq hratio hrg0x0 hsc1x1 hsf hwr hzd; omega
  have hf : 3*x=20 := by linarith
  clear badI hDeq hSeq hVeq ha hchg hcr0x0 hdeq hdl hep0 hg1_0 hg1c1x0 hg1c1x2 hlo hloss hpe1x0 hpeq hratio hrg0x0 hsc1x1 hsf hwr hzd; omega

private theorem step2zero40 {o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hrg1x0 : 6 * H ≤ 16 * az) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, hchg, hcr0x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hlo, hloss, hmcap, hpeq, hratio, hrg1x0, hsc1x1, hsf, hwr, hzd]

private theorem step2zero41 {a h o g1 yd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hlo, hm, hmcap, hpe1x0, hsf, hyd, hyy1]

private theorem step2zero42 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (ho : -1 ≤ o) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hlo, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step2zero43 {a o g1 zd P wp zz e2 k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdeq : k = 2 * kr) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hres : -11 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, hVeq, ha, hcf, hchgLo, hdeq, hg1c2x0, hg1c2x2, hlo, hloss, hnear1x0, ho, hpeq, hres, hsc0x1, hsf, hzd]

private theorem step2zero44 {o g1 yd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hm, hnear2x0, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step2zero45 {o g1 yd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr1x0, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hm, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step2zero46 {o g g1 yd zd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hm, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step2zero47 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hres : -11 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, hVeq, ha, hcf, hchgLo, hcr0x0, hdeq, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, hnear1x0, ho, hpeq, hres, hsc1x1, hsf, hwr, hzd]

private theorem step2zero48 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hchgLo, hcr0x0, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, hnear2x0, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step2zero49 {a o g g1 zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (ha : 0 ≤ a) (hchgLo : g1 - H ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, hpe1x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step2zero50 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (ho : -1 ≤ o) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step2zero51 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hmcap : m ≤ 2 * th) (ho : -1 ≤ o) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step2zero52 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hchgLo : g1 - H ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step2zero53 {o g1 zd wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hlo : -H ≤ 4 * lg) (hm : 0 ≤ m) (ho : -1 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway2x0, hchg, hdeq, hdl, hep0, hg1c0x0, hg1c0x1, hlo, hm, ho, hratio, hsf, hwp]

private theorem step2zero54 {a g1 zd zz k kr R x Vv sc chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -11 ≤ a + zz + 4 * sc) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hH, hSeq, hVeq, ha, haway2x0, hchg, hdeq, hg1c1x0, hg1c1x2, hlo, hnear1x0, hratio, hres, hzd]

private theorem step2zero55 {a h o g1 yd zd wp yy zz e2 k kr R x Vv sc chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -11 ≤ a + zz + 4 * sc) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway2x0, hchg, hdeq, hff, hg1c1x0, hg1c1x2, hh, hlo, hnear2x0, hratio, hres, hsf, hyd, hyy1]

private theorem step2zero56 {o g1 zd P wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hm : 0 ≤ m) (hnear3x0 : H ≤ lg) (ho : -1 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hH, hP, hSeq, hVeq, haway2x0, hcf, hchg, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hm, hnear3x0, ho, hratio, hsf]

private theorem step2zero57 {a g1 zd zz k kr R x Vv sc chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchgLo : g1 - H ≤ chg) (hdeq : k = 2 * kr) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 4 * lg) (hnear1x0 : 4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 3 * H) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -11 ≤ a + zz + 4 * sc) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hH, hSeq, hVeq, ha, haway2x0, hchgLo, hdeq, hg1c2x0, hg1c2x2, hlo, hnear1x0, hratio, hres, hzd]

private theorem step2zero58 {a h o g1 yd zd wp yy zz e2 k kr R x Vv sc chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hchgLo : g1 - H ≤ chg) (hdeq : k = 2 * kr) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 4 * lg) (hnear2x0 : 4 * (g1 + yd - wp) ≤ 3 * H) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -11 ≤ a + zz + 4 * sc) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway2x0, hchgLo, hdeq, hff, hg1c2x0, hg1c2x2, hh, hlo, hnear2x0, hratio, hres, hsf, hyd, hyy1]

private theorem step2zero59 {o g1 zd P wp m zz e2 k kr R x Vv sc ep chg H az lg : ℤ} (badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 16 ≤ H) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway2x0 : 4 * (4 * az - zd) ≤ -H) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - H ≤ chg) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x2 : zz = 1) (hm : 0 ≤ m) (hnear3x0 : H ≤ lg) (ho : -1 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hH, hP, hSeq, hVeq, haway2x0, hcf, hchgLo, hdeq, hdl, hep0, hg1c2x2, hm, hnear3x0, ho, hratio, hsf]

private theorem leaf2_zero_int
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
    10 * (g1 - R) ≤ 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 := by
  by_contra! bad
  have badI : 4 * k + 51 * x + 12 * zz + 8 * chg + (42) + 8 * lg - 8 * g1 + 1 ≤ 10 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; omega
  rcases haway with haway0x0 | haway1x0 | haway2x0
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step2zero0 badI hDeq hP haway0x0 hcf hchg hdl hep0 hg1c0x0 hg1c0x1 hloss hm ho hpeq hsc0x1 hsf
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · exact step2zero1 badI hDeq hP haway0x0 hcf hchg hcr0x0 hdl hep0 hg1c0x0 hg1c0x1 hloss hmcap ho hpeq hsc1x1 hsf hwr hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step2zero2 badI hDeq ha haway0x0 hchg hdl hep0 hff hg1c0x0 hg1c0x1 hh hm hpe0x1 hsf hwp hyy1
          · exact step2zero3 badI hDeq ha haway0x0 hchg hdl hep0 hff hg hg1c0x0 hg1c0x1 hh hmcap hpe1x0 hsf hwp hwr hyy1
        · exact step2zero4 badI hDeq hP haway0x0 hcf hchg hcr2x1 hdl hep0 hg1c0x0 hg1c0x1 hloss hmcap ho hpeq hsc1x1 hsf hwr hzd
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
      · exact step2zero5 hH hg1c1x0 hnear0x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2zero6 badI hDeq hH hSeq hVeq ha haway0x0 hchg hdeq hg1c1x0 hg1c1x2 hloss hnear1x0 hpeq hres hsc0x1 hsf hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2zero7 badI hDeq hH hSeq hVeq ha haway0x0 hchg hcr0x0 hdeq hep0 hg1c1x0 hg1c1x2 hloss hnear1x0 hpe0x0 hpeq hres hsc1x1 hsf hwr hzd
            · exact step2zero8 badI hDeq hH ha haway0x0 hchg hcr0x0 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hpe1x0 hpeq hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2zero9 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2zero10 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step2zero11 badI hDeq hH haway0x0 hchg hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2zero12 badI hDeq hH haway0x0 hchg hdl hep0 hg1c1x0 hg1c1x2 hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2zero13 badI hDeq hH haway0x0 hchg hcr0x0 hdl hep0 hg1c1x0 hg1c1x1 hg1c1x2 hloss hnear2x0 ho hpe0x0 hpeq hsc1x1 hsf hwr hyd
            · exact step2zero8 badI hDeq hH ha haway0x0 hchg hcr0x0 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hpe1x0 hpeq hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2zero9 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2zero10 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step2zero11 badI hDeq hH haway0x0 hchg hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2zero14 badI hDeq hP hcf hchg hdl hep0 hg1c1x0 hg1c1x2 hloss hm hnear3x0 ho hpeq hsc0x1 hsf
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step2zero15 badI hDeq hP hcf hchg hcr0x0 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hnear3x0 ho hpeq hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2zero9 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2zero10 badI hDeq hH haway0x0 hchg hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step2zero11 badI hDeq hH haway0x0 hchg hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
      · exact step2zero16 hH hg1c2x0 hnear0x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2zero17 badI hDeq hH hP hVeq ha haway0x0 hcf hchgLo hdeq hg1c2x0 hg1c2x2 hloss hnear1x0 ho hpeq hres hsc0x1 hsf hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step2zero18 badI hDeq hH hVeq ha haway0x0 hchgLo hcr0x0 hdeq hg hg1c2x0 hg1c2x2 hloss hmcap hnear1x0 ho hpeq hres hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2zero19 badI hDeq hH haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2zero20 badI hDeq hH haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step2zero21 badI hDeq hH haway0x0 hchgLo hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2zero22 badI hDeq hH haway0x0 hchgLo hdl hep0 hg1c2x0 hg1c2x2 hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step2zero23 badI hDeq hH haway0x0 hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hnear2x0 ho hpeq hsc1x1 hsf hwr hyd hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2zero19 badI hDeq hH haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2zero20 badI hDeq hH haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step2zero21 badI hDeq hH haway0x0 hchgLo hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step2zero24 badI hDeq hP hcf hchgLo hdl hep0 hg1c2x2 hloss hm hnear3x0 ho hpeq hsc0x1 hsf
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step2zero25 badI hDeq hP hcf hchgLo hcr0x0 hdl hep0 hg1c2x2 hloss hmcap hnear3x0 ho hpeq hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step2zero19 badI hDeq hH haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2zero20 badI hDeq hH haway0x0 hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step2zero21 badI hDeq hH haway0x0 hchgLo hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step2zero26 badI hDeq hP hSeq hVeq ha haway1x0 hcf hchg hdeq hff hg1c0x0 hg1c0x1 hh hlo hloss hpeq hratio hsc0x1 hsf hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step2zero27 badI hDeq hP hSeq hVeq ha haway1x0 hcf hchg hdeq hep0 hff hg1c0x0 hg1c0x1 hh hlo hloss hpe0x0 hpe0x1 hpeq hratio hsc1x1 hsf hyy1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step2zero28 badI hDeq hSeq hVeq ha haway1x0 hcf hchg hdeq hg1c0x0 hg1c0x1 hlo hm hmcap hmp hpb0x1 hpe1x0 hratio hsf hwr
          · exact step2zero29 badI hDeq hP hSeq hVeq ha haway1x0 hcf hchg hdeq hep0 hff hg1c0x0 hg1c0x1 hh hlo hmcap hmp hpb1x1 hpe1x0 hratio hsf hwr hyy1
          · exact step2zero30 badI hDeq hP hSeq hVeq haway1x0 hcf hchg hdeq hep0 hg1c0x0 hg1c0x1 hh hlo hm hmp ho hpb2x1 hratio hsf hwr
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
          · exact step2zero5 hH hg1c1x0 hnear0x0
          · exact step2zero31 badI hDeq hH hSeq hVeq ha hchg hdeq hdl hep0 hg1c1x0 hg1c1x2 hlo hloss hm hnear1x0 hpeq hsc0x1 hsf hzd
          · exact step2zero32 badI hDeq hH hVeq ha haway1x0 hchg hdeq hff hg1c1x0 hg1c1x2 hh hlo hloss hnear2x0 hpeq hratio hres hsc0x1 hsf hyd hyy1
          · exact step2zero14 badI hDeq hP hcf hchg hdl hep0 hg1c1x0 hg1c1x2 hloss hm hnear3x0 ho hpeq hsc0x1 hsf
        · exact step2zero33 badI hDeq hH hchg hcr1x0 hdl hep0 hg1c1x0 hg1c1x2 hlo hloss hm ho hpeq hsc0x1 hsf hyd
        · exact step2zero34 badI hDeq hH hchg hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hlo hloss hm ho hpeq hsc0x1 hsf hyd
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
            · exact step2zero5 hH hg1c1x0 hnear0x0
            · exact step2zero35 badI hDeq hH hSeq hVeq ha hchg hcr0x0 hdeq hep0 hg1c1x0 hg1c1x2 hlo hloss hnear1x0 hpe0x0 hpeq hres hsc1x1 hsf hwr hzd
            · exact step2zero36 badI hDeq hH hchg hcr0x0 hdl hep0 hg1c1x0 hg1c1x1 hg1c1x2 hlo hloss hnear2x0 ho hpe0x0 hpeq hsc1x1 hsf hwr hyd
            · exact step2zero15 badI hDeq hP hcf hchg hcr0x0 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hnear3x0 ho hpeq hsc1x1 hsf hwr hzd
          · exact step2zero37 badI hDeq hH ha hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hlo hm hpe0x1 hsf hyd hyy1
          · exact step2zero38 badI hDeq hH ha hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hlo hpe0x1 hsc1x0 hsf hwr hyd hyy1
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · rcases hrg with hrg0x0 | hrg1x0
            · exact step2zero39 badI hDeq hSeq hVeq ha hchg hcr0x0 hdeq hdl hep0 hg1_0 hg1c1x0 hg1c1x2 hlo hloss hpe1x0 hpeq hratio hrg0x0 hsc1x1 hsf hwr hzd
            · exact step2zero40 badI hDeq hH hSeq hVeq hchg hcr0x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hlo hloss hmcap hpeq hratio hrg1x0 hsc1x1 hsf hwr hzd
          · exact step2zero41 badI hDeq hH ha hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hlo hm hmcap hpe1x0 hsf hyd hyy1
          · exact step2zero42 badI hDeq hH hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hlo hmcap ho hpe1x0 hsf hwr hyd hyy1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
          · exact step2zero16 hH hg1c2x0 hnear0x0
          · exact step2zero43 badI hDeq hH hP hVeq ha hcf hchgLo hdeq hg1c2x0 hg1c2x2 hlo hloss hnear1x0 ho hpeq hres hsc0x1 hsf hzd
          · exact step2zero44 badI hDeq hH hchgLo hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
          · exact step2zero24 badI hDeq hP hcf hchgLo hdl hep0 hg1c2x2 hloss hm hnear3x0 ho hpeq hsc0x1 hsf
        · exact step2zero45 badI hDeq hH hchgLo hcr1x0 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hm ho hpeq hsc0x1 hsf hyd
        · exact step2zero46 badI hDeq hH hchgLo hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hm ho hpeq hsc0x1 hsf hyd
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
            · exact step2zero16 hH hg1c2x0 hnear0x0
            · exact step2zero47 badI hDeq hH hP hVeq ha hcf hchgLo hcr0x0 hdeq hg1c2x0 hg1c2x2 hlo hloss hmcap hnear1x0 ho hpeq hres hsc1x1 hsf hwr hzd
            · exact step2zero48 badI hDeq hH ha hchgLo hcr0x0 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo hnear2x0 hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step2zero25 badI hDeq hP hcf hchgLo hcr0x0 hdl hep0 hg1c2x2 hloss hmcap hnear3x0 ho hpeq hsc1x1 hsf hwr hzd
          · exact step2zero49 badI hDeq hH ha hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap hpe1x0 hpeq hsc1x1 hsf hwr hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step2zero50 badI hDeq hH hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · exact step2zero51 badI hDeq hH hchgLo hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo hmcap ho hpe1x0 hsf hwr hyd hyy1
        · exact step2zero52 badI hDeq hH hchgLo hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · exact step2zero53 badI hDeq hH hSeq hVeq haway2x0 hchg hdeq hdl hep0 hg1c0x0 hg1c0x1 hlo hm ho hratio hsf hwp
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
      · exact step2zero5 hH hg1c1x0 hnear0x0
      · exact step2zero54 badI hH hSeq hVeq ha haway2x0 hchg hdeq hg1c1x0 hg1c1x2 hlo hnear1x0 hratio hres hzd
      · exact step2zero55 badI hDeq hH hSeq hVeq ha haway2x0 hchg hdeq hff hg1c1x0 hg1c1x2 hh hlo hnear2x0 hratio hres hsf hyd hyy1
      · exact step2zero56 badI hDeq hH hP hSeq hVeq haway2x0 hcf hchg hdeq hdl hep0 hg1c1x0 hg1c1x2 hm hnear3x0 ho hratio hsf
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0 | hnear3x0
      · exact step2zero16 hH hg1c2x0 hnear0x0
      · exact step2zero57 badI hH hSeq hVeq ha haway2x0 hchgLo hdeq hg1c2x0 hg1c2x2 hlo hnear1x0 hratio hres hzd
      · exact step2zero58 badI hDeq hH hSeq hVeq ha haway2x0 hchgLo hdeq hff hg1c2x0 hg1c2x2 hh hlo hnear2x0 hratio hres hsf hyd hyy1
      · exact step2zero59 badI hDeq hH hP hSeq hVeq haway2x0 hcf hchgLo hdeq hdl hep0 hg1c2x2 hm hnear3x0 ho hratio hsf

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
    10 * (n.secondNumerator - n.firstDirection) ≤
      4 * n.determinant + 51 * n.terminalDenominator + 12 * n.finalSource + 8 * charge + k.lossPowerBonus6416_2 + 8 * lg - 8 * n.secondNumerator := by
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
    have hgoal := leaf2_exterior_int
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
    have hgoal := leaf2_high_int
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
    have hgoal := leaf2_exception_int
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
    have hgoal := leaf2_three_int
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
    have hgoal := leaf2_one_int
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
    have hgoal := leaf2_zero_int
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
  -43 * alphaThreeCredit D x + 23 * terminalSiteCredit (fun i => D.k i = 1) x +
    42 * terminalSiteCredit (fun i => D.k i = 0) x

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
      -43 * (D.n3 : ℤ) + 23 * (D.n1 : ℤ) + 42 * (D.n0 : ℤ) := by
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

