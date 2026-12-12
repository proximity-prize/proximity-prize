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

def TerminalSiteKind.lossPowerBonus6416_0 : TerminalSiteKind → ℤ
  | .three => -456
  | .one => 256
  | .zero => 720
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

private theorem step0exterior0 {o g1 zd P wp m zz e2 k kr loss R fw x Vv sc ep chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway0x0 : 4 * az - zd ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, hSeq, hVeq, haway0x0, hcf, hdeq, hdl, hep0, hg1c0x0, hg1c0x1, hloss, hm, ho, hpeq, hratio, hsc0x1, hsf]

private theorem step0exterior1 {o g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway0x0 : 4 * az - zd ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, hSeq, hVeq, haway0x0, hcf, hdeq, hdl, hep0, hg1c0x0, hg1c0x1, hloss, hm, hmcap, ho, hpeq, hratio, hsc1x1, hsf]

private theorem step0exterior2 {o g1 zd wp m zz e2 k kr loss R fw x Vv sc ep chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway0x0 : 4 * az - zd ≤ lg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  omega

private theorem step0exterior3 {o g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway0x0 : 4 * az - zd ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x0 : th ≤ 2 * m) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) : False := by
  omega

private theorem step0exterior4 {g1 H : ℤ} (hH : 32 ≤ H) (hg1c2x0 : g1 = H) (hnear0x0 : g1 = 0) : False := by
  linarith only [hH, hg1c2x0, hnear0x0]

private theorem step0exterior5 {a o g1 zd P wp m zz e2 k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 4 * az - zd ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, hVeq, ha, haway0x0, hcf, hdeq, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hm, hnear1x0, ho, hpeq, hratio, hsc0x1, hsf, hzd]

private theorem step0exterior6 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 4 * az - zd ≤ lg) (hcf : P = e2 + 2 * wp) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, hVeq, ha, haway0x0, hcf, hcr0x0, hdeq, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hnear1x0, ho, hpeq, hratio, hsc1x1, hsf, hwr, hzd]

private theorem step0exterior7 {a o g1 yd zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 4 * az - zd ≤ lg) (hcr1x0 : wp = g1 + yd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway0x0, hcr1x0, hdeq, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hnear1x0, ho, hpeq, hratio, hsc1x1, hsf, hyd, hzd]

private theorem step0exterior8 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hcr2x0, hcr2x1, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step0exterior9 {o g1 yd P wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hP, hcf, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hm, hnear2x0, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step0exterior10 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hnear2x0, ho, hpeq, hsc1x1, hsf, hwp, hwr, hyd, hzd]

private theorem step0exterior11 {o g1 yd zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway0x0 : 4 * az - zd ≤ lg) (hcr1x0 : wp = g1 + yd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway0x0, hcr1x0, hdeq, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hnear2x0, ho, hpeq, hratio, hsc1x1, hsf, hyd]

private theorem step0exterior12 {g1 H : ℤ} (hH : 32 ≤ H) (hg1c3x0 : 2 * H ≤ g1) (hnear0x0 : g1 = 0) : False := by
  linarith only [hH, hg1c3x0, hnear0x0]

private theorem step0exterior13 {a o g1 zd P wp m zz e2 k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 4 * az - zd ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, hVeq, ha, haway0x0, hcf, hdeq, hdl, hep0, hg1c3x0, hg1c3x2, hloss, hm, hnear1x0, ho, hpeq, hratio, hsc0x1, hsf, hzd]

private theorem step0exterior14 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 4 * az - zd ≤ lg) (hcf : P = e2 + 2 * wp) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, hVeq, ha, haway0x0, hcf, hcr0x0, hdeq, hdl, hep0, hg1c3x0, hg1c3x2, hloss, hmcap, hnear1x0, ho, hpeq, hratio, hsc1x1, hsf, hwr, hzd]

private theorem step0exterior15 {a o g1 yd zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 4 * az - zd ≤ lg) (hcr1x0 : wp = g1 + yd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway0x0, hcr1x0, hdeq, hdl, hep0, hg1c3x0, hg1c3x2, hloss, hmcap, hnear1x0, ho, hpeq, hratio, hsc1x1, hsf, hyd, hzd]

private theorem step0exterior16 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hcr2x0, hcr2x1, hdl, hep0, hg1c3x0, hg1c3x2, hlo, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step0exterior17 {o g1 yd P wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hP, hcf, hdl, hep0, hg1c3x0, hg1c3x2, hloss, hm, hnear2x0, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step0exterior18 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hcr0x0, hdl, hep0, hg1c3x0, hg1c3x2, hloss, hmcap, hnear2x0, ho, hpeq, hsc1x1, hsf, hwp, hwr, hyd, hzd]

private theorem step0exterior19 {o g1 yd zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway0x0 : 4 * az - zd ≤ lg) (hcr1x0 : wp = g1 + yd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway0x0, hcr1x0, hdeq, hdl, hep0, hg1c3x0, hg1c3x2, hloss, hmcap, hnear2x0, ho, hpeq, hratio, hsc1x1, hsf, hyd]

private theorem step0exterior20 {o g1 zd P wp zz e2 k kr loss R fw x Vv sc chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : zd - 4 * az ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, hSeq, hVeq, haway1x0, hcf, hdeq, hg1c0x0, hg1c0x1, hloss, ho, hpeq, hratio, hsc0x1, hsf]

private theorem step0exterior21 {o g1 zd P wp zz e2 k kr loss R fw x Vv sc chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : zd - 4 * az ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  omega

private theorem step0exterior22 {a o g1 zd P wp m zz e2 k kr loss R fw x Vv sc ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, hSeq, hVeq, ha, hcf, hdeq, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hm, hnear1x0, ho, hpeq, hsc0x1, hsf, hzd]

private theorem step0exterior23 {a o g1 zd P wp m zz e2 k kr loss R fw x Vv sc ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, hSeq, hVeq, ha, hcf, hdeq, hdl, hep0, hg1c3x0, hg1c3x2, hloss, hm, hnear1x0, ho, hpeq, hsc0x1, hsf, hzd]

private theorem step0exterior24 {a h o g1 zd wp m yy zz e2 th k kr loss R fw x Vv sc ep chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : zd - 4 * az ≤ lg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpe0x1 : ep ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step0exterior25 {o g g1 zd P wp zz e2 k kr R x Vv sc pb chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : zd - 4 * az ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb0x1 : pb = 0) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, hSeq, hVeq, haway1x0, hcf, hdeq, hg, hg1c0x0, hg1c0x1, hmp, ho, hpb0x1, hratio, hsf]

private theorem step0exterior26 {h o g g1 zd P wp m zz e2 th k kr R x Vv sc ep pb chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : zd - 4 * az ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hm : 0 ≤ m) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hP, hSeq, hVeq, haway1x0, hcf, hdeq, hep0, hg1c0x0, hg1c0x1, hh, hm, hmp, ho, hpb1x1, hratio, hsf, hwr]

private theorem step0exterior27 {a h o g g1 zd P wp m yy zz e2 th k kr R x Vv sc ep pb chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : zd - 4 * az ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step0exterior28 {o g g1 zd P wp zz e2 k kr R x Vv sc pb chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : zd - 4 * az ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hg : 0 ≤ g) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb0x1 : pb = 0) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, hSeq, hVeq, haway1x0, hcf, hdeq, hg, hg1c1x0, hg1c1x1, hmp, ho, hpb0x1, hratio, hsf]

private theorem step0exterior29 {h o g g1 zd P wp m zz e2 th k kr R x Vv sc ep pb chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : zd - 4 * az ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hh : 0 ≤ h) (hm : 0 ≤ m) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hP, hSeq, hVeq, haway1x0, hcf, hdeq, hep0, hg1c1x0, hg1c1x1, hh, hm, hmp, ho, hpb1x1, hratio, hsf, hwr]

private theorem step0exterior30 {a h o g g1 zd P wp m yy zz e2 th k kr R x Vv sc ep pb chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : zd - 4 * az ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hh : 0 ≤ h) (hmp : g - R - pb ≤ P) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe0x0 : ep ≤ th - m) (hpe0x1 : ep ≤ a + 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step0exterior31 {h o g g1 zd P wp m zz e2 th k kr R x Vv sc ep pb chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : zd - 4 * az ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hh : 0 ≤ h) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb2x0 : 0 ≤ th - ep - h) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  omega

private theorem step0exterior32 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = H) (hg1c2x2 : zz = 0) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, ha, hcr0x0, hdeq, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, hnear1x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step0exterior33 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : g1 = H) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 8 * lg) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step0exterior34 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : g1 = H) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 8 * lg) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step0exterior35 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x2 : zz = 0) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hcr0x0, hdeq, hdl, hep0, hg1c3x0, hg1c3x2, hlo, hloss, hmcap, hnear1x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step0exterior36 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x1 : zd = 0) (hg1c3x2 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 8 * lg) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c3x0, hg1c3x1, hg1c3x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step0exterior37 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c3x0 : 2 * H ≤ g1) (hg1c3x1 : zd = 0) (hg1c3x2 : zz = 0) (hh : 0 ≤ h) (hlo : -H ≤ 8 * lg) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c3x0, hg1c3x1, hg1c3x2, hh, hlo, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem leaf0_exterior_int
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
    (chg H az : ℤ) (hH : 32 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 0 ∧ zz = 1) ∨ (g1 = H ∧ zd = 0 ∧ zz = 0) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 0)) (lg : ℤ) (hlo : -H ≤ 8 * lg)
    (haway : 4 * az - zd ≤ lg ∨ zd - 4 * az ≤ lg)
    (hnear : g1 = 0 ∨ 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H ∨ 8 * (g1 + yd - wp) ≤ 8 * lg + H) :
    120 * (g1 - R) ≤ 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 := by
  by_contra! bad
  have badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; omega
  rcases haway with haway0x0 | haway1x0
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩ | ⟨hg1c3x0,hg1c3x1,hg1c3x2⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step0exterior0 badI hDeq hP hSeq hVeq haway0x0 hcf hdeq hdl hep0 hg1c0x0 hg1c0x1 hloss hm ho hpeq hratio hsc0x1 hsf
      · exact step0exterior1 badI hDeq hP hSeq hVeq haway0x0 hcf hdeq hdl hep0 hg1c0x0 hg1c0x1 hloss hm hmcap ho hpeq hratio hsc1x1 hsf
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step0exterior2 badI hDeq hSeq hVeq haway0x0 hdeq hdl hep0 hg1c1x0 hg1c1x1 hloss hm ho hpeq hratio hsc0x1 hsf hwp
      · exact step0exterior3 badI hDeq hP hSeq hVeq haway0x0 hcf hdeq hdl hep0 hg1c1x0 hg1c1x1 hloss hmcap ho hpeq hratio hsc1x0 hsc1x1 hsf
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0
      · exact step0exterior4 hH hg1c2x0 hnear0x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step0exterior5 badI hDeq hH hP hVeq ha haway0x0 hcf hdeq hdl hep0 hg1c2x0 hg1c2x2 hloss hm hnear1x0 ho hpeq hratio hsc0x1 hsf hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0exterior6 badI hDeq hH hP hVeq ha haway0x0 hcf hcr0x0 hdeq hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hnear1x0 ho hpeq hratio hsc1x1 hsf hwr hzd
          · exact step0exterior7 badI hDeq hH hSeq hVeq ha haway0x0 hcr1x0 hdeq hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hnear1x0 ho hpeq hratio hsc1x1 hsf hyd hzd
          · exact step0exterior8 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step0exterior9 badI hDeq hP hcf hdl hep0 hg1c2x0 hg1c2x2 hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0exterior10 badI hDeq hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hnear2x0 ho hpeq hsc1x1 hsf hwp hwr hyd hzd
          · exact step0exterior11 badI hDeq hH hSeq hVeq haway0x0 hcr1x0 hdeq hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hnear2x0 ho hpeq hratio hsc1x1 hsf hyd
          · exact step0exterior8 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0
      · exact step0exterior12 hH hg1c3x0 hnear0x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step0exterior13 badI hDeq hH hP hVeq ha haway0x0 hcf hdeq hdl hep0 hg1c3x0 hg1c3x2 hloss hm hnear1x0 ho hpeq hratio hsc0x1 hsf hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0exterior14 badI hDeq hH hP hVeq ha haway0x0 hcf hcr0x0 hdeq hdl hep0 hg1c3x0 hg1c3x2 hloss hmcap hnear1x0 ho hpeq hratio hsc1x1 hsf hwr hzd
          · exact step0exterior15 badI hDeq hH hSeq hVeq ha haway0x0 hcr1x0 hdeq hdl hep0 hg1c3x0 hg1c3x2 hloss hmcap hnear1x0 ho hpeq hratio hsc1x1 hsf hyd hzd
          · exact step0exterior16 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c3x0 hg1c3x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step0exterior17 badI hDeq hH hP hcf hdl hep0 hg1c3x0 hg1c3x2 hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0exterior18 badI hDeq hH hcr0x0 hdl hep0 hg1c3x0 hg1c3x2 hloss hmcap hnear2x0 ho hpeq hsc1x1 hsf hwp hwr hyd hzd
          · exact step0exterior19 badI hDeq hH hSeq hVeq haway0x0 hcr1x0 hdeq hdl hep0 hg1c3x0 hg1c3x2 hloss hmcap hnear2x0 ho hpeq hratio hsc1x1 hsf hyd
          · exact step0exterior16 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c3x0 hg1c3x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩ | ⟨hg1c3x0,hg1c3x1,hg1c3x2⟩
      · exact step0exterior20 badI hDeq hP hSeq hVeq haway1x0 hcf hdeq hg1c0x0 hg1c0x1 hloss ho hpeq hratio hsc0x1 hsf
      · exact step0exterior21 badI hDeq hP hSeq hVeq haway1x0 hcf hdeq hg1c1x0 hg1c1x1 hloss ho hpeq hratio hsc0x1 hsf
      · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0
        · exact step0exterior4 hH hg1c2x0 hnear0x0
        · exact step0exterior22 badI hDeq hH hP hSeq hVeq ha hcf hdeq hdl hep0 hg1c2x0 hg1c2x2 hloss hm hnear1x0 ho hpeq hsc0x1 hsf hzd
        · exact step0exterior9 badI hDeq hP hcf hdl hep0 hg1c2x0 hg1c2x2 hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
      · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0
        · exact step0exterior12 hH hg1c3x0 hnear0x0
        · exact step0exterior23 badI hDeq hH hP hSeq hVeq ha hcf hdeq hdl hep0 hg1c3x0 hg1c3x2 hloss hm hnear1x0 ho hpeq hsc0x1 hsf hzd
        · exact step0exterior17 badI hDeq hH hP hcf hdl hep0 hg1c3x0 hg1c3x2 hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
    · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩ | ⟨hg1c3x0,hg1c3x1,hg1c3x2⟩
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step0exterior24 badI hDeq hSeq hVeq haway1x0 hdeq hep0 hff hg1c0x0 hg1c0x1 hh hloss ho hpe0x0 hpe0x1 hpeq hratio hsc1x1 hsf hwp hyy1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step0exterior25 badI hDeq hP hSeq hVeq haway1x0 hcf hdeq hg hg1c0x0 hg1c0x1 hmp ho hpb0x1 hratio hsf
          · exact step0exterior26 badI hDeq hP hSeq hVeq haway1x0 hcf hdeq hep0 hg1c0x0 hg1c0x1 hh hm hmp ho hpb1x1 hratio hsf hwr
          · exact step0exterior27 badI hDeq hP hSeq hVeq haway1x0 hcf hdeq hep0 hff hg hg1c0x0 hg1c0x1 hh hmp ho hpb2x1 hpe1x0 hratio hsf hwr hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step0exterior28 badI hDeq hP hSeq hVeq haway1x0 hcf hdeq hg hg1c1x0 hg1c1x1 hmp ho hpb0x1 hratio hsf
          · exact step0exterior29 badI hDeq hP hSeq hVeq haway1x0 hcf hdeq hep0 hg1c1x0 hg1c1x1 hh hm hmp ho hpb1x1 hratio hsf hwr
          · exact step0exterior30 badI hDeq hP hSeq hVeq haway1x0 hcf hdeq hep0 hff hg1c1x0 hg1c1x1 hh hmp hpb2x1 hpe0x0 hpe0x1 hratio hsc1x0 hsf hwr hyy1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step0exterior28 badI hDeq hP hSeq hVeq haway1x0 hcf hdeq hg hg1c1x0 hg1c1x1 hmp ho hpb0x1 hratio hsf
          · exact step0exterior29 badI hDeq hP hSeq hVeq haway1x0 hcf hdeq hep0 hg1c1x0 hg1c1x1 hh hm hmp ho hpb1x1 hratio hsf hwr
          · exact step0exterior31 badI hDeq hP hSeq hVeq haway1x0 hcf hdeq hep0 hg1c1x0 hg1c1x1 hh hmp ho hpb2x0 hpb2x1 hratio hsc1x0 hsf hwr
      · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0
        · exact step0exterior4 hH hg1c2x0 hnear0x0
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0exterior32 badI hDeq hSeq hVeq ha hcr0x0 hdeq hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap hnear1x0 hpeq hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step0exterior33 badI hDeq hH hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step0exterior34 badI hDeq hH hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step0exterior8 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0exterior10 badI hDeq hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hnear2x0 ho hpeq hsc1x1 hsf hwp hwr hyd hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step0exterior33 badI hDeq hH hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step0exterior34 badI hDeq hH hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step0exterior8 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0
        · exact step0exterior12 hH hg1c3x0 hnear0x0
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0exterior35 badI hDeq hH hSeq hVeq ha hcr0x0 hdeq hdl hep0 hg1c3x0 hg1c3x2 hlo hloss hmcap hnear1x0 hpeq hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step0exterior36 badI hDeq hH hcr1x0 hcr1x1 hdl hep0 hff hg1c3x0 hg1c3x1 hg1c3x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step0exterior37 badI hDeq hH hcr1x0 hcr1x1 hdl hep0 hff hg1c3x0 hg1c3x1 hg1c3x2 hh hlo hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step0exterior16 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c3x0 hg1c3x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0exterior18 badI hDeq hH hcr0x0 hdl hep0 hg1c3x0 hg1c3x2 hloss hmcap hnear2x0 ho hpeq hsc1x1 hsf hwp hwr hyd hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step0exterior36 badI hDeq hH hcr1x0 hcr1x1 hdl hep0 hff hg1c3x0 hg1c3x1 hg1c3x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step0exterior37 badI hDeq hH hcr1x0 hcr1x1 hdl hep0 hff hg1c3x0 hg1c3x1 hg1c3x2 hh hlo hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step0exterior16 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c3x0 hg1c3x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd


private theorem step0high0 {a o g1 zd wp m zz e2 k kr R x Vv sc ep chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (haway0x0 : 4 * az - zd ≤ lg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hm : 0 ≤ m) (ho : 0 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, ha, haway0x0, hdeq, hdl, hep0, hg1c0x0, hg1c0x1, hm, ho, hratio, hres, hsf, hwp]

private theorem step0high1 {g1 H : ℤ} (hH : 32 ≤ H) (hg1c1x0 : g1 = H) (hnear0x0 : g1 = 0) : False := by
  linarith only [hH, hg1c1x0, hnear0x0]

private theorem step0high2 {a o g1 zd P wp m zz e2 k loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hP : 0 ≤ P) (ha : a = 0) (haway0x0 : 4 * az - zd ≤ lg) (hcf : P = e2 + 2 * wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, ha, haway0x0, hcf, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hm, hnear1x0, ho, hpeq, hratio, hres, hsc0x1, hsf, hzd]

private theorem step0high3 {a o g g1 zd wp m zz e2 th k loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (ha : a = 0) (haway0x0 : 4 * az - zd ≤ lg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg : 0 ≤ g) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, haway0x0, hcr0x0, hdl, hep0, hg, hg1c1x0, hg1c1x2, hloss, hmcap, hnear1x0, ho, hpeq, hratio, hres, hsc1x1, hsf, hwr, hzd]

private theorem step0high4 {a o g1 yd zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (haway0x0 : 4 * az - zd ≤ lg) (hcr1x0 : wp = g1 + yd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway0x0, hcr1x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hnear1x0, ho, hpeq, hratio, hsc1x1, hsf, hyd, hzd]

private theorem step0high5 {a o g g1 yd zd wp m zz e2 th k loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (ha : a = 0) (haway0x0 : 4 * az - zd ≤ lg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, haway0x0, hcr2x0, hcr2x1, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hnear1x0, ho, hpeq, hratio, hres, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step0high6 {o g1 yd P wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  omega

private theorem step0high7 {a o g g1 yd zd wp m zz e2 th k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg : 0 ≤ g) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  rcases (show az - x ≤ (0) ∨ (1) ≤ az - x by omega) with split2|split2
  · rcases (show e2 ≤ (-1) ∨ (0) ≤ e2 by omega) with split1|split1
    · linarith only [badI, hDeq, hSeq, hVeq, ha, hcr0x0, hdeq, hg, hg1c1x0, hg1c1x2, hloss, hmcap, hnear2x0, ho, hpeq, hratio, hres, hsc1x1, hsf, hwr, hyd, hzd, split2, split1]
    · linarith only [badI, hDeq, hSeq, hVeq, ha, hcr0x0, hdeq, hg, hg1c1x0, hg1c1x2, hloss, hmcap, hnear2x0, ho, hpeq, hratio, hres, hsc1x1, hsf, hwr, hyd, hzd, split2, split1]
  · linarith only [badI, hDeq, hSeq, hVeq, ha, hcr0x0, hdeq, hg, hg1c1x0, hg1c1x2, hloss, hmcap, hnear2x0, ho, hpeq, hratio, hres, hsc1x1, hsf, hwr, hyd, hzd, split2]

private theorem step0high8 {o g1 yd zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway0x0 : 4 * az - zd ≤ lg) (hcr1x0 : wp = g1 + yd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway0x0, hcr1x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hnear2x0, ho, hpeq, hratio, hsc1x1, hsf, hyd]

private theorem step0high9 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hcr2x0, hcr2x1, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hnear2x0, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step0high10 {g1 H : ℤ} (hH : 32 ≤ H) (hg1c2x0 : 2 * H ≤ g1) (hnear0x0 : g1 = 0) : False := by
  linarith only [hH, hg1c2x0, hnear0x0]

private theorem step0high11 {a o g1 zd P wp m zz e2 k loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hP : 0 ≤ P) (ha : a = 0) (haway0x0 : 4 * az - zd ≤ lg) (hcf : P = e2 + 2 * wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, ha, haway0x0, hcf, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hm, hnear1x0, ho, hpeq, hratio, hres, hsc0x1, hsf, hzd]

private theorem step0high12 {a o g g1 zd wp m zz e2 th k loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (ha : a = 0) (haway0x0 : 4 * az - zd ≤ lg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg : 0 ≤ g) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, haway0x0, hcr0x0, hdl, hep0, hg, hg1c2x0, hg1c2x2, hloss, hmcap, hnear1x0, ho, hpeq, hratio, hres, hsc1x1, hsf, hwr, hzd]

private theorem step0high13 {a o g1 yd zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (haway0x0 : 4 * az - zd ≤ lg) (hcr1x0 : wp = g1 + yd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway0x0, hcr1x0, hdeq, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hnear1x0, ho, hpeq, hratio, hsc1x1, hsf, hyd, hzd]

private theorem step0high14 {a o g g1 yd zd wp m zz e2 th k loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (ha : a = 0) (haway0x0 : 4 * az - zd ≤ lg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, haway0x0, hcr2x0, hcr2x1, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hnear1x0, ho, hpeq, hratio, hres, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step0high15 {o g1 yd P wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hP, hcf, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hm, hnear2x0, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step0high16 {o g g1 yd zd P wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, hcf, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hnear2x0, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step0high17 {o g1 yd zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway0x0 : 4 * az - zd ≤ lg) (hcr1x0 : wp = g1 + yd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway0x0, hcr1x0, hdeq, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hnear2x0, ho, hpeq, hratio, hsc1x1, hsf, hyd]

private theorem step0high18 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hcr2x0, hcr2x1, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hnear2x0, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step0high19 {o g1 zd P wp zz e2 k kr loss R fw x Vv sc chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : zd - 4 * az ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, hSeq, hVeq, haway1x0, hcf, hdeq, hg1c0x0, hg1c0x1, hloss, ho, hpeq, hratio, hsc0x1, hsf]

private theorem step0high20 {a o g1 zd wp m zz e2 k kr R x Vv sc ep chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (haway1x0 : zd - 4 * az ≤ lg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, ha, haway1x0, hdeq, hep0, hg1c0x0, hg1c0x1, hm, ho, hpe0x1, hratio, hsf, hwp]

private theorem step0high21 {o g g1 zd P wp zz e2 k kr R x Vv sc pb chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : zd - 4 * az ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb0x1 : pb = 0) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, hSeq, hVeq, haway1x0, hcf, hdeq, hg, hg1c0x0, hg1c0x1, hmp, ho, hpb0x1, hratio, hsf]

private theorem step0high22 {a h o g g1 zd P wp m zz e2 th k kr R x Vv sc ep pb chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (haway1x0 : zd - 4 * az ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, ha, haway1x0, hcf, hdeq, hep0, hg1c0x0, hg1c0x1, hh, hmcap, hmp, ho, hpb1x1, hpe1x0, hratio, hsf, hwp, hwr]

private theorem step0high23 {a h o g g1 zd P wp m yy zz e2 th k kr R x Vv sc ep pb chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (haway1x0 : zd - 4 * az ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb2x0 : 0 ≤ th - ep - h) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyy0 : 0 ≤ yy) : False := by
  omega

private theorem step0high24 {a o g1 zd P wp zz e2 k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hres : 0 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, hSeq, hVeq, ha, hcf, hdeq, hg1c1x0, hg1c1x2, hloss, hnear1x0, ho, hpeq, hres, hsc0x1, hsf, hzd]

private theorem step0high25 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  rcases (show Vv ≤ (0) ∨ (1) ≤ Vv by omega) with split2|split2
  · linarith only [badI, hDeq, hSeq, hVeq, ha, hcr0x0, hdeq, hg1c1x0, hg1c1x2, hlo, hloss, hmcap, hnear1x0, hpeq, hratio, hres, hsc1x1, hsf, hwr, hzd, split2]
  · rcases (show az - x ≤ (0) ∨ (1) ≤ az - x by omega) with split1|split1
    · linarith only [badI, hDeq, hSeq, hVeq, ha, hcr0x0, hdeq, hg1c1x0, hg1c1x2, hlo, hloss, hmcap, hnear1x0, hpeq, hratio, hres, hsc1x1, hsf, hwr, hzd, split2, split1]
    · linarith only [badI, hDeq, hSeq, hVeq, ha, hcr0x0, hdeq, hg1c1x0, hg1c1x2, hlo, hloss, hmcap, hnear1x0, hpeq, hratio, hres, hsc1x1, hsf, hwr, hzd, split2, split1]

private theorem step0high26 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 8 * lg) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step0high27 {a o g g1 yd zd wp m zz e2 th k R x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (ha : a = 0) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hlo : -H ≤ 8 * lg) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, ha, hcr1x0, hcr1x1, hdl, hep0, hg1c1x0, hg1c1x1, hg1c1x2, hlo, hmcap, ho, hpe1x0, hsf, hwr, hyd]

private theorem step0high28 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hcr2x0, hcr2x1, hdl, hep0, hg1c1x0, hg1c1x2, hlo, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step0high29 {a o g1 zd P wp zz e2 k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hres : 0 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, hVeq, ha, hcf, hdeq, hg1c2x0, hg1c2x2, hlo, hloss, hnear1x0, ho, hpeq, hres, hsc0x1, hsf, hzd]

private theorem step0high30 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hVeq : Vv = kr - 2 * x) (ha : a = 0) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (hpeq : fw = wp + (R - g1)) (hres : 0 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hVeq, ha, hcr0x0, hdeq, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, hnear1x0, hpeq, hres, hsc1x1, hsf, hwr, hzd]

private theorem step0high31 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 8 * lg) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step0high32 {a o g g1 yd zd wp m zz e2 th k R x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (ha : a = 0) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hlo : -H ≤ 8 * lg) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, ha, hcr1x0, hcr1x1, hdl, hep0, hg1c2x0, hg1c2x1, hg1c2x2, hlo, hmcap, ho, hpe1x0, hsf, hwr, hyd]

private theorem step0high33 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hcr2x0, hcr2x1, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem leaf0_high_int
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
    (hres : 0 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 32 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (lg : ℤ) (hlo : -H ≤ 8 * lg)
    (haway : 4 * az - zd ≤ lg ∨ zd - 4 * az ≤ lg)
    (hnear : g1 = 0 ∨ 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H ∨ 8 * (g1 + yd - wp) ≤ 8 * lg + H) :
    120 * (g1 - R) ≤ 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 := by
  by_contra! bad
  have badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; omega
  rcases haway with haway0x0 | haway1x0
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · exact step0high0 badI hDeq hSeq hVeq ha haway0x0 hdeq hdl hep0 hg1c0x0 hg1c0x1 hm ho hratio hres hsf hwp
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0
      · exact step0high1 hH hg1c1x0 hnear0x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step0high2 badI hDeq hH hP ha haway0x0 hcf hdl hep0 hg1c1x0 hg1c1x2 hloss hm hnear1x0 ho hpeq hratio hres hsc0x1 hsf hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0high3 badI hDeq hH ha haway0x0 hcr0x0 hdl hep0 hg hg1c1x0 hg1c1x2 hloss hmcap hnear1x0 ho hpeq hratio hres hsc1x1 hsf hwr hzd
          · exact step0high4 badI hDeq hH hSeq hVeq ha haway0x0 hcr1x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hnear1x0 ho hpeq hratio hsc1x1 hsf hyd hzd
          · exact step0high5 badI hDeq hH ha haway0x0 hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hnear1x0 ho hpeq hratio hres hsc1x1 hsf hwr hyd hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step0high6 badI hDeq hP hcf hdl hep0 hg1c1x0 hg1c1x2 hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0high7 badI hDeq hSeq hVeq ha hcr0x0 hdeq hg hg1c1x0 hg1c1x2 hloss hmcap hnear2x0 ho hpeq hratio hres hsc1x1 hsf hwr hyd hzd
          · exact step0high8 badI hDeq hH hSeq hVeq haway0x0 hcr1x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hnear2x0 ho hpeq hratio hsc1x1 hsf hyd
          · exact step0high9 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hnear2x0 ho hpeq hsc1x1 hsf hwr hyd hzd
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0
      · exact step0high10 hH hg1c2x0 hnear0x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step0high11 badI hDeq hH hP ha haway0x0 hcf hdl hep0 hg1c2x0 hg1c2x2 hloss hm hnear1x0 ho hpeq hratio hres hsc0x1 hsf hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0high12 badI hDeq hH ha haway0x0 hcr0x0 hdl hep0 hg hg1c2x0 hg1c2x2 hloss hmcap hnear1x0 ho hpeq hratio hres hsc1x1 hsf hwr hzd
          · exact step0high13 badI hDeq hH hSeq hVeq ha haway0x0 hcr1x0 hdeq hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hnear1x0 ho hpeq hratio hsc1x1 hsf hyd hzd
          · exact step0high14 badI hDeq hH ha haway0x0 hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hnear1x0 ho hpeq hratio hres hsc1x1 hsf hwr hyd hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step0high15 badI hDeq hH hP hcf hdl hep0 hg1c2x0 hg1c2x2 hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0high16 badI hDeq hH hP hcf hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hnear2x0 ho hpeq hsc1x1 hsf hwr hyd hzd
          · exact step0high17 badI hDeq hH hSeq hVeq haway0x0 hcr1x0 hdeq hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hnear2x0 ho hpeq hratio hsc1x1 hsf hyd
          · exact step0high18 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hnear2x0 ho hpeq hsc1x1 hsf hwr hyd hzd
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step0high19 badI hDeq hP hSeq hVeq haway1x0 hcf hdeq hg1c0x0 hg1c0x1 hloss ho hpeq hratio hsc0x1 hsf
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step0high20 badI hDeq hSeq hVeq ha haway1x0 hdeq hep0 hg1c0x0 hg1c0x1 hm ho hpe0x1 hratio hsf hwp
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step0high21 badI hDeq hP hSeq hVeq haway1x0 hcf hdeq hg hg1c0x0 hg1c0x1 hmp ho hpb0x1 hratio hsf
          · exact step0high22 badI hDeq hSeq hVeq ha haway1x0 hcf hdeq hep0 hg1c0x0 hg1c0x1 hh hmcap hmp ho hpb1x1 hpe1x0 hratio hsf hwp hwr
          · exact step0high23 badI hDeq hSeq hVeq ha haway1x0 hcf hdeq hep0 hff hg1c0x0 hg1c0x1 hmp ho hpb2x0 hpb2x1 hpe1x0 hratio hsf hwp hwr hyy0
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0
      · exact step0high1 hH hg1c1x0 hnear0x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step0high24 badI hDeq hH hP hSeq hVeq ha hcf hdeq hg1c1x0 hg1c1x2 hloss hnear1x0 ho hpeq hres hsc0x1 hsf hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0high25 badI hDeq hSeq hVeq ha hcr0x0 hdeq hg1c1x0 hg1c1x2 hlo hloss hmcap hnear1x0 hpeq hratio hres hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step0high26 badI hDeq hH hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step0high27 badI hDeq hH ha hcr1x0 hcr1x1 hdl hep0 hg1c1x0 hg1c1x1 hg1c1x2 hlo hmcap ho hpe1x0 hsf hwr hyd
          · exact step0high28 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step0high6 badI hDeq hP hcf hdl hep0 hg1c1x0 hg1c1x2 hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0high7 badI hDeq hSeq hVeq ha hcr0x0 hdeq hg hg1c1x0 hg1c1x2 hloss hmcap hnear2x0 ho hpeq hratio hres hsc1x1 hsf hwr hyd hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step0high26 badI hDeq hH hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step0high27 badI hDeq hH ha hcr1x0 hcr1x1 hdl hep0 hg1c1x0 hg1c1x1 hg1c1x2 hlo hmcap ho hpe1x0 hsf hwr hyd
          · exact step0high9 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hnear2x0 ho hpeq hsc1x1 hsf hwr hyd hzd
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0
      · exact step0high10 hH hg1c2x0 hnear0x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step0high29 badI hDeq hH hP hVeq ha hcf hdeq hg1c2x0 hg1c2x2 hlo hloss hnear1x0 ho hpeq hres hsc0x1 hsf hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0high30 badI hDeq hH hVeq ha hcr0x0 hdeq hg1c2x0 hg1c2x2 hlo hloss hmcap hnear1x0 hpeq hres hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step0high31 badI hDeq hH hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step0high32 badI hDeq hH ha hcr1x0 hcr1x1 hdl hep0 hg1c2x0 hg1c2x1 hg1c2x2 hlo hmcap ho hpe1x0 hsf hwr hyd
          · exact step0high33 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step0high15 badI hDeq hH hP hcf hdl hep0 hg1c2x0 hg1c2x2 hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0high16 badI hDeq hH hP hcf hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hnear2x0 ho hpeq hsc1x1 hsf hwr hyd hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step0high31 badI hDeq hH hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step0high32 badI hDeq hH ha hcr1x0 hcr1x1 hdl hep0 hg1c2x0 hg1c2x1 hg1c2x2 hlo hmcap ho hpe1x0 hsf hwr hyd
          · exact step0high18 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hnear2x0 ho hpeq hsc1x1 hsf hwr hyd hzd


private theorem step0exception0 {a h o g1 zd wp m yy zz e2 k kr R x Vv sc ep chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway0x0 : 4 * az - zd ≤ lg) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hm : 0 ≤ m) (ho : 0 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step0exception1 {g1 H : ℤ} (hH : 32 ≤ H) (hg1c1x0 : g1 = H) (hnear0x0 : g1 = 0) : False := by
  linarith only [hH, hg1c1x0, hnear0x0]

private theorem step0exception2 {a o g1 zd P wp m zz e2 k loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hP : 0 ≤ P) (ha : 1 ≤ a) (haway0x0 : 4 * az - zd ≤ lg) (hcf : P = e2 + 2 * wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, ha, haway0x0, hcf, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hm, hnear1x0, ho, hpeq, hratio, hres, hsc0x1, hsf, hzd]

private theorem step0exception3 {a o g g1 zd wp m zz e2 th k loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (ha : 1 ≤ a) (haway0x0 : 4 * az - zd ≤ lg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg : 0 ≤ g) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, haway0x0, hcr0x0, hdl, hep0, hg, hg1c1x0, hg1c1x2, hloss, hmcap, hnear1x0, ho, hpeq, hratio, hres, hsc1x1, hsf, hwr, hzd]

private theorem step0exception4 {a o g1 yd zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (haway0x0 : 4 * az - zd ≤ lg) (hcr1x0 : wp = g1 + yd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway0x0, hcr1x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hnear1x0, ho, hpeq, hratio, hsc1x1, hsf, hyd, hzd]

private theorem step0exception5 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hcr2x0, hcr2x1, hdl, hep0, hg1c1x0, hg1c1x2, hlo, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step0exception6 {o g1 yd P wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  omega

private theorem step0exception7 {o g g1 yd zd P wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (hcf : P = e2 + 2 * wp) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  rcases (show wp ≤ (0) ∨ (1) ≤ wp by omega) with split2|split2
  · rcases (show az ≤ (0) ∨ (1) ≤ az by omega) with split1|split1
    · linarith only [badI, hDeq, hP, hSeq, hVeq, hcf, hcr0x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hnear2x0, ho, hpeq, hratio, hsc1x1, hsf, hwr, hyd, hzd, split2, split1]
    · linarith only [badI, hDeq, hP, hSeq, hVeq, hcf, hcr0x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hnear2x0, ho, hpeq, hratio, hsc1x1, hsf, hwr, hyd, hzd, split2, split1]
  · linarith only [badI, hDeq, hP, hSeq, hVeq, hcf, hcr0x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hnear2x0, ho, hpeq, hratio, hsc1x1, hsf, hwr, hyd, hzd, split2]

private theorem step0exception8 {o g1 yd zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway0x0 : 4 * az - zd ≤ lg) (hcr1x0 : wp = g1 + yd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway0x0, hcr1x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hnear2x0, ho, hpeq, hratio, hsc1x1, hsf, hyd]

private theorem step0exception9 {g1 H : ℤ} (hH : 32 ≤ H) (hg1c2x0 : 2 * H ≤ g1) (hnear0x0 : g1 = 0) : False := by
  linarith only [hH, hg1c2x0, hnear0x0]

private theorem step0exception10 {a o g1 zd P wp m zz e2 k loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hP : 0 ≤ P) (ha : 1 ≤ a) (haway0x0 : 4 * az - zd ≤ lg) (hcf : P = e2 + 2 * wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, ha, haway0x0, hcf, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hm, hnear1x0, ho, hpeq, hratio, hres, hsc0x1, hsf, hzd]

private theorem step0exception11 {a o g g1 zd wp m zz e2 th k loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (ha : 1 ≤ a) (haway0x0 : 4 * az - zd ≤ lg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg : 0 ≤ g) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 0 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, haway0x0, hcr0x0, hdl, hep0, hg, hg1c2x0, hg1c2x2, hloss, hmcap, hnear1x0, ho, hpeq, hratio, hres, hsc1x1, hsf, hwr, hzd]

private theorem step0exception12 {a o g1 yd zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (haway0x0 : 4 * az - zd ≤ lg) (hcr1x0 : wp = g1 + yd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway0x0, hcr1x0, hdeq, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hnear1x0, ho, hpeq, hratio, hsc1x1, hsf, hyd, hzd]

private theorem step0exception13 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hcr2x0, hcr2x1, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step0exception14 {o g1 yd P wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hP, hcf, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hm, hnear2x0, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step0exception15 {o g g1 yd zd P wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, hcf, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hnear2x0, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step0exception16 {o g1 yd zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway0x0 : 4 * az - zd ≤ lg) (hcr1x0 : wp = g1 + yd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway0x0, hcr1x0, hdeq, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hnear2x0, ho, hpeq, hratio, hsc1x1, hsf, hyd]

private theorem step0exception17 {o g1 zd P wp zz e2 k kr loss R fw x Vv sc chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : zd - 4 * az ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, hSeq, hVeq, haway1x0, hcf, hdeq, hg1c0x0, hg1c0x1, hloss, ho, hpeq, hratio, hsc0x1, hsf]

private theorem step0exception18 {a h o g g1 zd wp m yy zz e2 th k kr R x Vv sc ep chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (haway1x0 : zd - 4 * az ≤ lg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hpe0x1 : ep ≤ a + 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step0exception19 {a o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc pb chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (haway1x0 : zd - 4 * az ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hSeq, hVeq, ha, haway1x0, hcf, hdeq, hg1c0x0, hg1c0x1, hloss, hmcap, hmp, hpb0x1, hpe1x0, hpeq, hratio, hsc1x1, hsf, hwr]

private theorem step0exception20 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x Vv sc ep pb chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (haway1x0 : zd - 4 * az ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hP, hSeq, hVeq, ha, haway1x0, hcf, hdeq, hep0, hg1c0x0, hg1c0x1, hh, hloss, hmp, ho, hpb1x1, hpe1x0, hpeq, hratio, hsc1x1, hsf, hwr]

private theorem step0exception21 {a h o g g1 zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (haway1x0 : zd - 4 * az ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step0exception22 {a o g g1 zd wp zz e2 k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg : 0 ≤ g) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hres : 0 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hcr0x0, hdeq, hg, hg1c1x0, hg1c1x2, hloss, hnear1x0, ho, hpeq, hres, hsc0x1, hsf, hzd]

private theorem step0exception23 {o g1 yd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hcr1x0, hdl, hep0, hg1c1x0, hg1c1x2, hlo, hloss, hm, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step0exception24 {o g g1 yd zd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hcr2x0, hcr2x1, hdl, hep0, hg1c1x0, hg1c1x2, hlo, hloss, hm, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step0exception25 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hcr0x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hnear1x0, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step0exception26 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  rcases (show az - x ≤ (0) ∨ (1) ≤ az - x by omega) with split1|split1
  · linarith only [badI, hDeq, hSeq, hVeq, ha, hcr0x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hlo, hloss, hmcap, hpe1x0, hpeq, hratio, hsc1x1, hsf, hwr, hzd, split1]
  · linarith only [badI, hDeq, hSeq, hVeq, ha, hcr0x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hlo, hloss, hmcap, hpe1x0, hpeq, hratio, hsc1x1, hsf, hwr, hzd, split1]

private theorem step0exception27 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 8 * lg) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step0exception28 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 8 * lg) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hlo, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step0exception29 {a o g g1 zd wp zz e2 k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg : 0 ≤ g) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hres : 0 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hVeq, ha, hcr0x0, hdeq, hg, hg1c2x0, hg1c2x2, hlo, hloss, hnear1x0, ho, hpeq, hres, hsc0x1, hsf, hzd]

private theorem step0exception30 {o g1 yd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hcr1x0, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hm, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step0exception31 {o g g1 yd zd wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hcr2x0, hcr2x1, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hm, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step0exception32 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hVeq : Vv = kr - 2 * x) (ha : 1 ≤ a) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (hpeq : fw = wp + (R - g1)) (hres : 0 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hVeq, ha, hcr0x0, hdeq, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, hnear1x0, hpeq, hres, hsc1x1, hsf, hwr, hzd]

private theorem step0exception33 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 8 * lg) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step0exception34 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hlo : -H ≤ 8 * lg) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem leaf0_exception_int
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
    (hres : 0 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 32 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (lg : ℤ) (hlo : -H ≤ 8 * lg)
    (haway : 4 * az - zd ≤ lg ∨ zd - 4 * az ≤ lg)
    (hnear : g1 = 0 ∨ 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H ∨ 8 * (g1 + yd - wp) ≤ 8 * lg + H) :
    120 * (g1 - R) ≤ 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 := by
  by_contra! bad
  have badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (0) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; omega
  rcases haway with haway0x0 | haway1x0
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · exact step0exception0 badI hDeq hSeq hVeq haway0x0 hdeq hdl hep0 hff hg1c0x0 hg1c0x1 hh hm ho hratio hres hsf hwp hyy1
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0
      · exact step0exception1 hH hg1c1x0 hnear0x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step0exception2 badI hDeq hH hP ha haway0x0 hcf hdl hep0 hg1c1x0 hg1c1x2 hloss hm hnear1x0 ho hpeq hratio hres hsc0x1 hsf hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0exception3 badI hDeq hH ha haway0x0 hcr0x0 hdl hep0 hg hg1c1x0 hg1c1x2 hloss hmcap hnear1x0 ho hpeq hratio hres hsc1x1 hsf hwr hzd
          · exact step0exception4 badI hDeq hH hSeq hVeq ha haway0x0 hcr1x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hnear1x0 ho hpeq hratio hsc1x1 hsf hyd hzd
          · exact step0exception5 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step0exception6 badI hDeq hP hcf hdl hep0 hg1c1x0 hg1c1x2 hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0exception7 badI hDeq hP hSeq hVeq hcf hcr0x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hnear2x0 ho hpeq hratio hsc1x1 hsf hwr hyd hzd
          · exact step0exception8 badI hDeq hH hSeq hVeq haway0x0 hcr1x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hnear2x0 ho hpeq hratio hsc1x1 hsf hyd
          · exact step0exception5 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0
      · exact step0exception9 hH hg1c2x0 hnear0x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step0exception10 badI hDeq hH hP ha haway0x0 hcf hdl hep0 hg1c2x0 hg1c2x2 hloss hm hnear1x0 ho hpeq hratio hres hsc0x1 hsf hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0exception11 badI hDeq hH ha haway0x0 hcr0x0 hdl hep0 hg hg1c2x0 hg1c2x2 hloss hmcap hnear1x0 ho hpeq hratio hres hsc1x1 hsf hwr hzd
          · exact step0exception12 badI hDeq hH hSeq hVeq ha haway0x0 hcr1x0 hdeq hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hnear1x0 ho hpeq hratio hsc1x1 hsf hyd hzd
          · exact step0exception13 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step0exception14 badI hDeq hH hP hcf hdl hep0 hg1c2x0 hg1c2x2 hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0exception15 badI hDeq hH hP hcf hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hnear2x0 ho hpeq hsc1x1 hsf hwr hyd hzd
          · exact step0exception16 badI hDeq hH hSeq hVeq haway0x0 hcr1x0 hdeq hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hnear2x0 ho hpeq hratio hsc1x1 hsf hyd
          · exact step0exception13 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step0exception17 badI hDeq hP hSeq hVeq haway1x0 hcf hdeq hg1c0x0 hg1c0x1 hloss ho hpeq hratio hsc0x1 hsf
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step0exception18 badI hDeq hSeq hVeq ha haway1x0 hdeq hep0 hff hg hg1c0x0 hg1c0x1 hh hpe0x1 hratio hsc1x0 hsf hwp hwr hyy1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step0exception19 badI hDeq hSeq hVeq ha haway1x0 hcf hdeq hg1c0x0 hg1c0x1 hloss hmcap hmp hpb0x1 hpe1x0 hpeq hratio hsc1x1 hsf hwr
          · exact step0exception20 badI hDeq hP hSeq hVeq ha haway1x0 hcf hdeq hep0 hg1c0x0 hg1c0x1 hh hloss hmp ho hpb1x1 hpe1x0 hpeq hratio hsc1x1 hsf hwr
          · exact step0exception21 badI hDeq hSeq hVeq ha haway1x0 hcf hdeq hep0 hff hg1c0x0 hg1c0x1 hh hloss hmp hpb2x0 hpb2x1 hpeq hratio hsc1x1 hsf hwp hwr hyy1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0
          · exact step0exception1 hH hg1c1x0 hnear0x0
          · exact step0exception22 badI hDeq hH hSeq hVeq ha hcr0x0 hdeq hg hg1c1x0 hg1c1x2 hloss hnear1x0 ho hpeq hres hsc0x1 hsf hzd
          · exact step0exception6 badI hDeq hP hcf hdl hep0 hg1c1x0 hg1c1x2 hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
        · exact step0exception23 badI hDeq hH hcr1x0 hdl hep0 hg1c1x0 hg1c1x2 hlo hloss hm ho hpeq hsc0x1 hsf hyd
        · exact step0exception24 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hlo hloss hm ho hpeq hsc0x1 hsf hyd
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0
            · exact step0exception1 hH hg1c1x0 hnear0x0
            · exact step0exception25 badI hDeq hH hSeq hVeq ha hcr0x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hnear1x0 hpe0x0 hpeq hsc1x1 hsf hwr hzd
            · exact step0exception7 badI hDeq hP hSeq hVeq hcf hcr0x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hnear2x0 ho hpeq hratio hsc1x1 hsf hwr hyd hzd
          · exact step0exception26 badI hDeq hSeq hVeq ha hcr0x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hlo hloss hmcap hpe1x0 hpeq hratio hsc1x1 hsf hwr hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step0exception27 badI hDeq hH hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · exact step0exception28 badI hDeq hH hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hlo hmcap ho hpe1x0 hsf hwr hyd hyy1
        · exact step0exception5 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0
          · exact step0exception9 hH hg1c2x0 hnear0x0
          · exact step0exception29 badI hDeq hH hVeq ha hcr0x0 hdeq hg hg1c2x0 hg1c2x2 hlo hloss hnear1x0 ho hpeq hres hsc0x1 hsf hzd
          · exact step0exception14 badI hDeq hH hP hcf hdl hep0 hg1c2x0 hg1c2x2 hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
        · exact step0exception30 badI hDeq hH hcr1x0 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hm ho hpeq hsc0x1 hsf hyd
        · exact step0exception31 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hm ho hpeq hsc0x1 hsf hyd
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0
          · exact step0exception9 hH hg1c2x0 hnear0x0
          · exact step0exception32 badI hDeq hH hVeq ha hcr0x0 hdeq hg1c2x0 hg1c2x2 hlo hloss hmcap hnear1x0 hpeq hres hsc1x1 hsf hwr hzd
          · exact step0exception15 badI hDeq hH hP hcf hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hnear2x0 ho hpeq hsc1x1 hsf hwr hyd hzd
        · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
          · exact step0exception33 badI hDeq hH hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
          · exact step0exception34 badI hDeq hH hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo hmcap ho hpe1x0 hsf hwr hyd hyy1
        · exact step0exception13 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd


private theorem step0three0 {a h o g1 zd P wp m yy zz e2 k kr R x Vv sc ep chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (-456) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (haway0x0 : 4 * az - zd ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 2 ≤ h) (hm : 0 ≤ m) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : 18 ≤ a + zz + 4 * sc) (hsf : o = 2 * e2 + zz) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step0three1 {a h o g1 zd wp m yy zz e2 k kr R x Vv sc ep chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (-456) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (haway1x0 : zd - 4 * az ≤ lg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 2 ≤ h) (hm : 0 ≤ m) (hpe0x1 : ep ≤ a + 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step0three2 {a h o g g1 zd P wp m yy zz e2 th k kr R x Vv sc pb chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (-456) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (haway1x0 : zd - 4 * az ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 2 ≤ h) (hmcap : m + 4 ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step0three3 {a h o g g1 zd P wp m yy zz e2 th k kr R x Vv sc ep pb chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (-456) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (haway1x0 : zd - 4 * az ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 2 ≤ h) (hmcap : m + 4 ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step0three4 {a h o g g1 zd P wp m yy zz e2 th k kr R x Vv sc ep pb chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (-456) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (haway1x0 : zd - 4 * az ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 2 ≤ h) (hmp : g - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step0three5 {g1 H : ℤ} (hH : 32 ≤ H) (hg1c1x0 : g1 = H) (hnear0x0 : g1 = 0) : False := by
  linarith only [hH, hg1c1x0, hnear0x0]

private theorem step0three6 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (-456) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hmcap : m + 4 ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (hpeq : fw = wp + (R - g1)) (hres : 18 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, hcr0x0, hdeq, hg1c1x0, hg1c1x2, hloss, hm, hmcap, hnear1x0, hpeq, hres, hsc0x1, hsf, hwr, hzd]

private theorem step0three7 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (-456) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hcr0x0 : wp = g + zd) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hmcap : m + 4 ≤ 2 * th) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (hpeq : fw = wp + (R - g1)) (hres : 18 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcr0x0, hff, hg1c1x0, hg1c1x2, hh, hloss, hm, hmcap, hnear2x0, hpeq, hres, hsc0x1, hsf, hwr, hyd, hyy1, hzd]

private theorem step0three8 {a h o g1 yd wp m yy zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (-456) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (ha : a = 1) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hlo, hloss, hm, hpeq, hsc0x1, hsf, hyd, hyy1]

private theorem step0three9 {a h o g g1 yd zd wp m yy zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (-456) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (ha : a = 1) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hlo, hloss, hm, hpeq, hsc0x1, hsf, hyd, hyy1]

private theorem step0three10 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (-456) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (hpeq : fw = wp + (R - g1)) (hres : 18 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hVeq, ha, hcr0x0, hdeq, hg1c1x0, hg1c1x2, hlo, hloss, hmcap, hnear1x0, hpeq, hres, hsc1x1, hsf, hwr, hzd]

private theorem step0three11 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (-456) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hcr0x0 : wp = g + zd) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (hpeq : fw = wp + (R - g1)) (hres : 18 ≤ a + zz + 4 * sc) (hsc1x0 : th ≤ 2 * m) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcr0x0, hff, hg1c1x0, hg1c1x2, hh, hloss, hmcap, hnear2x0, hpeq, hres, hsc1x0, hsc1x1, hsf, hwr, hyd, hyy1, hzd]

private theorem step0three12 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (-456) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 8 * lg) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step0three13 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (-456) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (ha : a = 1) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 8 * lg) (hmcap : m + 4 ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hlo, hmcap, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step0three14 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (-456) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (ha : a = 1) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hlo, hloss, hmcap, hpeq, hsc1x1, hsf, hwr, hyd, hyy1, hzd]

private theorem step0three15 {g1 H : ℤ} (hH : 32 ≤ H) (hg1c2x0 : 2 * H ≤ g1) (hnear0x0 : g1 = 0) : False := by
  linarith only [hH, hg1c2x0, hnear0x0]

private theorem step0three16 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (-456) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hmcap : m + 4 ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (hpeq : fw = wp + (R - g1)) (hres : 18 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hVeq, ha, hcr0x0, hdeq, hg1c2x0, hg1c2x2, hlo, hloss, hm, hmcap, hnear1x0, hpeq, hres, hsc0x1, hsf, hwr, hzd]

private theorem step0three17 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (-456) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (ha : a = 1) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hmcap : m + 4 ≤ 2 * th) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, hcr0x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hloss, hm, hmcap, hnear2x0, hpeq, hsc0x1, hsf, hwr, hyd, hyy1, hzd]

private theorem step0three18 {a h o g1 yd wp m yy zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (-456) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (ha : a = 1) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hlo, hloss, hm, hpeq, hsc0x1, hsf, hyd, hyy1]

private theorem step0three19 {a h o g g1 yd zd wp m yy zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (-456) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (ha : a = 1) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hlo, hloss, hm, hpeq, hsc0x1, hsf, hyd, hyy1]

private theorem step0three20 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (-456) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hVeq : Vv = kr - 2 * x) (ha : a = 1) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (hpeq : fw = wp + (R - g1)) (hres : 18 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hVeq, ha, hcr0x0, hdeq, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, hnear1x0, hpeq, hres, hsc1x1, hsf, hwr, hzd]

private theorem step0three21 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (-456) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (ha : a = 1) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (hpeq : fw = wp + (R - g1)) (hsc1x0 : th ≤ 2 * m) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, hcr0x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hloss, hmcap, hnear2x0, hpeq, hsc1x0, hsc1x1, hsf, hwr, hyd, hyy1, hzd]

private theorem step0three22 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (-456) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 8 * lg) (ho : 0 ≤ o) (hpe0x1 : ep ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step0three23 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (-456) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 8 * lg) (hmcap : m + 4 ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step0three24 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (-456) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (ha : a = 1) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hlo, hloss, hmcap, hpeq, hsc1x1, hsf, hwr, hyd, hyy1, hzd]

private theorem leaf0_three_int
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
    (hres : 18 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 32 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (lg : ℤ) (hlo : -H ≤ 8 * lg)
    (haway : 4 * az - zd ≤ lg ∨ zd - 4 * az ≤ lg)
    (hnear : g1 = 0 ∨ 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H ∨ 8 * (g1 + yd - wp) ≤ 8 * lg + H) :
    120 * (g1 - R) ≤ 52 * k + 584 * x + 104 * zz + 0 * chg + (-456) + 104 * lg - 91 * g1 := by
  by_contra! bad
  have badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (-456) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
    · rcases haway with haway0x0 | haway1x0
      · exact step0three0 badI hDeq hP hSeq hVeq ha haway0x0 hcf hdeq hdl hep0 hff hg1c0x0 hg1c0x1 hh hm hratio hres hsf hyy1
      · exact step0three1 badI hDeq hSeq hVeq ha haway1x0 hdeq hep0 hff hg1c0x0 hg1c0x1 hh hm hpe0x1 hratio hsf hwp hyy1
    · rcases haway with haway0x0 | haway1x0
      · exact step0three0 badI hDeq hP hSeq hVeq ha haway0x0 hcf hdeq hdl hep0 hff hg1c0x0 hg1c0x1 hh hm hratio hres hsf hyy1
      · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
        · exact step0three2 badI hDeq hSeq hVeq ha haway1x0 hcf hdeq hff hg1c0x0 hg1c0x1 hh hmcap hmp hpb0x1 hpe1x0 hratio hsf hwp hwr hyy1
        · exact step0three3 badI hDeq hSeq hVeq ha haway1x0 hcf hdeq hep0 hff hg1c0x0 hg1c0x1 hh hmcap hmp hpb1x1 hpe1x0 hratio hsf hwp hwr hyy1
        · exact step0three4 badI hDeq hSeq hVeq ha haway1x0 hcf hdeq hep0 hff hg1c0x0 hg1c0x1 hh hmp hpb2x0 hpb2x1 hpe1x0 hratio hsf hwp hwr hyy1
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0
        · exact step0three5 hH hg1c1x0 hnear0x0
        · exact step0three6 badI hDeq hH hSeq hVeq ha hcr0x0 hdeq hg1c1x0 hg1c1x2 hloss hm hmcap hnear1x0 hpeq hres hsc0x1 hsf hwr hzd
        · exact step0three7 badI hDeq hSeq ha hcr0x0 hff hg1c1x0 hg1c1x2 hh hloss hm hmcap hnear2x0 hpeq hres hsc0x1 hsf hwr hyd hyy1 hzd
      · exact step0three8 badI hDeq hH ha hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hlo hloss hm hpeq hsc0x1 hsf hyd hyy1
      · exact step0three9 badI hDeq hH ha hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x2 hh hlo hloss hm hpeq hsc0x1 hsf hyd hyy1
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0
        · exact step0three5 hH hg1c1x0 hnear0x0
        · exact step0three10 badI hDeq hVeq ha hcr0x0 hdeq hg1c1x0 hg1c1x2 hlo hloss hmcap hnear1x0 hpeq hres hsc1x1 hsf hwr hzd
        · exact step0three11 badI hDeq hSeq ha hcr0x0 hff hg1c1x0 hg1c1x2 hh hloss hmcap hnear2x0 hpeq hres hsc1x0 hsc1x1 hsf hwr hyd hyy1 hzd
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step0three12 badI hDeq hH hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
        · exact step0three13 badI hDeq hH ha hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hlo hmcap hpe1x0 hsf hwr hyd hyy1
      · exact step0three14 badI hDeq hH ha hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x2 hh hlo hloss hmcap hpeq hsc1x1 hsf hwr hyd hyy1 hzd
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0
        · exact step0three15 hH hg1c2x0 hnear0x0
        · exact step0three16 badI hDeq hH hVeq ha hcr0x0 hdeq hg1c2x0 hg1c2x2 hlo hloss hm hmcap hnear1x0 hpeq hres hsc0x1 hsf hwr hzd
        · exact step0three17 badI hDeq hH ha hcr0x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hloss hm hmcap hnear2x0 hpeq hsc0x1 hsf hwr hyd hyy1 hzd
      · exact step0three18 badI hDeq hH ha hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hlo hloss hm hpeq hsc0x1 hsf hyd hyy1
      · exact step0three19 badI hDeq hH ha hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x2 hh hlo hloss hm hpeq hsc0x1 hsf hyd hyy1
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0
        · exact step0three15 hH hg1c2x0 hnear0x0
        · exact step0three20 badI hDeq hH hVeq ha hcr0x0 hdeq hg1c2x0 hg1c2x2 hlo hloss hmcap hnear1x0 hpeq hres hsc1x1 hsf hwr hzd
        · exact step0three21 badI hDeq hH ha hcr0x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hloss hmcap hnear2x0 hpeq hsc1x0 hsc1x1 hsf hwr hyd hyy1 hzd
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step0three22 badI hDeq hH hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
        · exact step0three23 badI hDeq hH hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo hmcap ho hpe1x0 hsf hwr hyd hyy1
      · exact step0three24 badI hDeq hH ha hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x2 hh hlo hloss hmcap hpeq hsc1x1 hsf hwr hyd hyy1 hzd


private theorem step0one0 {a h o g1 zd P wp m yy zz e2 k kr R x Vv sc ep chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (256) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway0x0 : 4 * az - zd ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hm : 0 ≤ m) (ho : -1 ≤ o) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -10 ≤ a + zz + 4 * sc) (hsf : o = 2 * e2 + zz) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step0one1 {g1 H : ℤ} (hH : 32 ≤ H) (hg1c1x0 : g1 = H) (hnear0x0 : g1 = 0) : False := by
  linarith only [hH, hg1c1x0, hnear0x0]

private theorem step0one2 {a o g1 zd P wp m zz e2 k loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (256) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hP : 0 ≤ P) (ha : 0 ≤ a) (haway0x0 : 4 * az - zd ≤ lg) (hcf : P = e2 + 2 * wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -10 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, ha, haway0x0, hcf, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hm, hnear1x0, ho, hpeq, hratio, hres, hsc0x1, hsf, hzd]

private theorem step0one3 {a o g g1 zd wp m zz e2 th k loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (256) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (ha : 0 ≤ a) (haway0x0 : 4 * az - zd ≤ lg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg : 0 ≤ g) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -10 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, haway0x0, hcr0x0, hdl, hep0, hg, hg1c1x0, hg1c1x2, hloss, hmcap, hnear1x0, ho, hpeq, hratio, hres, hsc1x1, hsf, hwr, hzd]

private theorem step0one4 {a o g1 yd zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (256) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 4 * az - zd ≤ lg) (hcr1x0 : wp = g1 + yd) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway0x0, hcr1x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hnear1x0, ho, hpeq, hratio, hsc1x1, hsf, hyd, hzd]

private theorem step0one5 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (256) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hcr2x0, hcr2x1, hdl, hep0, hg1c1x0, hg1c1x2, hlo, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step0one6 {a h o g1 yd P wp yy zz e2 k loss R fw x sc chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (256) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hres : -10 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step0one7 {o g g1 yd zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (256) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x0 : th ≤ 2 * m) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  rcases (show fw ≤ (-1) ∨ (0) ≤ fw by omega) with split2|split2
  · rcases (show az - x ≤ (0) ∨ (1) ≤ az - x by omega) with split1|split1
    · linarith only [badI, hDeq, hSeq, hVeq, hcr0x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hnear2x0, ho, hpeq, hratio, hsc1x0, hsc1x1, hsf, hwr, hyd, hzd, split2, split1]
    · linarith only [badI, hDeq, hSeq, hVeq, hcr0x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hnear2x0, ho, hpeq, hratio, hsc1x0, hsc1x1, hsf, hwr, hyd, hzd, split2, split1]
  · rcases (show x ≤ (-1) ∨ (0) ≤ x by omega) with split1|split1
    · linarith only [badI, hDeq, hSeq, hVeq, hcr0x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hnear2x0, ho, hpeq, hratio, hsc1x0, hsc1x1, hsf, hwr, hyd, hzd, split2, split1]
    · linarith only [badI, hDeq, hSeq, hVeq, hcr0x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hnear2x0, ho, hpeq, hratio, hsc1x0, hsc1x1, hsf, hwr, hyd, hzd, split2, split1]

private theorem step0one8 {o g1 yd zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (256) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway0x0 : 4 * az - zd ≤ lg) (hcr1x0 : wp = g1 + yd) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway0x0, hcr1x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hnear2x0, ho, hpeq, hratio, hsc1x1, hsf, hyd]

private theorem step0one9 {g1 H : ℤ} (hH : 32 ≤ H) (hg1c2x0 : 2 * H ≤ g1) (hnear0x0 : g1 = 0) : False := by
  linarith only [hH, hg1c2x0, hnear0x0]

private theorem step0one10 {a o g1 zd P wp m zz e2 k loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (256) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hP : 0 ≤ P) (ha : 0 ≤ a) (haway0x0 : 4 * az - zd ≤ lg) (hcf : P = e2 + 2 * wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -10 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, ha, haway0x0, hcf, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hm, hnear1x0, ho, hpeq, hratio, hres, hsc0x1, hsf, hzd]

private theorem step0one11 {a o g g1 zd wp m zz e2 th k loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (256) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (ha : 0 ≤ a) (haway0x0 : 4 * az - zd ≤ lg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg : 0 ≤ g) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -10 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, haway0x0, hcr0x0, hdl, hep0, hg, hg1c2x0, hg1c2x2, hloss, hmcap, hnear1x0, ho, hpeq, hratio, hres, hsc1x1, hsf, hwr, hzd]

private theorem step0one12 {a o g1 yd zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (256) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 4 * az - zd ≤ lg) (hcr1x0 : wp = g1 + yd) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway0x0, hcr1x0, hdeq, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hnear1x0, ho, hpeq, hratio, hsc1x1, hsf, hyd, hzd]

private theorem step0one13 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (256) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hcr2x0, hcr2x1, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step0one14 {o g1 yd P wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (256) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hP, hcf, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hm, hnear2x0, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step0one15 {o g g1 yd zd P wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (256) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, hcf, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hnear2x0, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step0one16 {o g1 yd zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (256) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway0x0 : 4 * az - zd ≤ lg) (hcr1x0 : wp = g1 + yd) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway0x0, hcr1x0, hdeq, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hnear2x0, ho, hpeq, hratio, hsc1x1, hsf, hyd]

private theorem step0one17 {a h o g1 zd P wp yy zz e2 k kr loss R fw x Vv sc chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (256) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway1x0 : zd - 4 * az ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step0one18 {a h o g1 zd wp m yy zz e2 th k kr loss R fw x Vv sc ep chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (256) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway1x0 : zd - 4 * az ≤ lg) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hpe0x0 : ep ≤ th - m) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step0one19 {a o g g1 zd P wp m zz e2 th k kr R x Vv sc pb chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (256) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway1x0 : zd - 4 * az ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  omega

private theorem step0one20 {a h o g g1 zd P wp m yy zz e2 th k kr R x Vv sc ep pb chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (256) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway1x0 : zd - 4 * az ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hm : 0 ≤ m) (hmp : g - 1 - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step0one21 {a h o g g1 zd P wp m yy zz e2 th k kr R x Vv sc ep pb chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (256) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway1x0 : zd - 4 * az ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hmp : g - 1 - R - pb ≤ P) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpe1x0 : th - m - 1 - a = 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step0one22 {a o g1 zd P wp zz e2 k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (256) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hres : -10 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, hSeq, hVeq, ha, hcf, hdeq, hg1c1x0, hg1c1x2, hloss, hnear1x0, ho, hpeq, hres, hsc0x1, hsf, hzd]

private theorem step0one23 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (256) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  rcases (show zd ≤ (0) ∨ (1) ≤ zd by omega) with split3|split3
  · rcases (show az - x ≤ (0) ∨ (1) ≤ az - x by omega) with split2|split2
    · rcases (show Vv ≤ (-1) ∨ (0) ≤ Vv by omega) with split1|split1
      · linarith only [badI, hDeq, hSeq, hVeq, ha, hcr0x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hlo, hloss, hmcap, hnear1x0, hpeq, hratio, hsc1x1, hsf, hwr, hzd, split3, split2, split1]
      · linarith only [badI, hDeq, hSeq, hVeq, ha, hcr0x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hlo, hloss, hmcap, hnear1x0, hpeq, hratio, hsc1x1, hsf, hwr, hzd, split3, split2, split1]
    · linarith only [badI, hDeq, hSeq, hVeq, ha, hcr0x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hlo, hloss, hmcap, hnear1x0, hpeq, hratio, hsc1x1, hsf, hwr, hzd, split3, split2]
  · linarith only [badI, hDeq, hSeq, hVeq, ha, hcr0x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hlo, hloss, hmcap, hnear1x0, hpeq, hratio, hsc1x1, hsf, hwr, hzd, split3]

private theorem step0one24 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (256) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 8 * lg) (ho : -1 ≤ o) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step0one25 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (256) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (ha : 0 ≤ a) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 8 * lg) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hlo, hmcap, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step0one26 {a o g1 zd P wp zz e2 k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (256) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hres : -10 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, hVeq, ha, hcf, hdeq, hg1c2x0, hg1c2x2, hlo, hloss, hnear1x0, ho, hpeq, hres, hsc0x1, hsf, hzd]

private theorem step0one27 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (256) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (hpeq : fw = wp + (R - g1)) (hres : -10 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hVeq, ha, hcr0x0, hdeq, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, hnear1x0, hpeq, hres, hsc1x1, hsf, hwr, hzd]

private theorem step0one28 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (256) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 8 * lg) (ho : -1 ≤ o) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step0one29 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (256) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 8 * lg) (hmcap : m ≤ 2 * th) (ho : -1 ≤ o) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, hmcap, ho, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem leaf0_one_int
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
    (hres : -10 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 32 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (lg : ℤ) (hlo : -H ≤ 8 * lg)
    (haway : 4 * az - zd ≤ lg ∨ zd - 4 * az ≤ lg)
    (hnear : g1 = 0 ∨ 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H ∨ 8 * (g1 + yd - wp) ≤ 8 * lg + H) :
    120 * (g1 - R) ≤ 52 * k + 584 * x + 104 * zz + 0 * chg + (256) + 104 * lg - 91 * g1 := by
  by_contra! bad
  have badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (256) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; omega
  rcases haway with haway0x0 | haway1x0
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · exact step0one0 badI hDeq hP hSeq hVeq haway0x0 hcf hdeq hdl hep0 hff hg1c0x0 hg1c0x1 hh hm ho hratio hres hsf hyy1
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0
      · exact step0one1 hH hg1c1x0 hnear0x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step0one2 badI hDeq hH hP ha haway0x0 hcf hdl hep0 hg1c1x0 hg1c1x2 hloss hm hnear1x0 ho hpeq hratio hres hsc0x1 hsf hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0one3 badI hDeq hH ha haway0x0 hcr0x0 hdl hep0 hg hg1c1x0 hg1c1x2 hloss hmcap hnear1x0 ho hpeq hratio hres hsc1x1 hsf hwr hzd
          · exact step0one4 badI hDeq hH hSeq hVeq ha haway0x0 hcr1x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hnear1x0 ho hpeq hratio hsc1x1 hsf hyd hzd
          · exact step0one5 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step0one6 badI hDeq hP hSeq hcf hff hg1c1x0 hg1c1x2 hh hloss hnear2x0 ho hpeq hres hsc0x1 hsf hyd hyy1
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0one7 badI hDeq hSeq hVeq hcr0x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hnear2x0 ho hpeq hratio hsc1x0 hsc1x1 hsf hwr hyd hzd
          · exact step0one8 badI hDeq hH hSeq hVeq haway0x0 hcr1x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hnear2x0 ho hpeq hratio hsc1x1 hsf hyd
          · exact step0one5 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0
      · exact step0one9 hH hg1c2x0 hnear0x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step0one10 badI hDeq hH hP ha haway0x0 hcf hdl hep0 hg1c2x0 hg1c2x2 hloss hm hnear1x0 ho hpeq hratio hres hsc0x1 hsf hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0one11 badI hDeq hH ha haway0x0 hcr0x0 hdl hep0 hg hg1c2x0 hg1c2x2 hloss hmcap hnear1x0 ho hpeq hratio hres hsc1x1 hsf hwr hzd
          · exact step0one12 badI hDeq hH hSeq hVeq ha haway0x0 hcr1x0 hdeq hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hnear1x0 ho hpeq hratio hsc1x1 hsf hyd hzd
          · exact step0one13 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step0one14 badI hDeq hH hP hcf hdl hep0 hg1c2x0 hg1c2x2 hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0one15 badI hDeq hH hP hcf hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hnear2x0 ho hpeq hsc1x1 hsf hwr hyd hzd
          · exact step0one16 badI hDeq hH hSeq hVeq haway0x0 hcr1x0 hdeq hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hnear2x0 ho hpeq hratio hsc1x1 hsf hyd
          · exact step0one13 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step0one17 badI hDeq hP hSeq hVeq ha haway1x0 hcf hdeq hff hg1c0x0 hg1c0x1 hh hloss hpeq hratio hsc0x1 hsf hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step0one18 badI hDeq hSeq hVeq ha haway1x0 hdeq hep0 hff hg1c0x0 hg1c0x1 hh hloss hpe0x0 hpe0x1 hpeq hratio hsc1x1 hsf hwp hyy1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step0one19 badI hDeq hSeq hVeq ha haway1x0 hcf hdeq hg1c0x0 hg1c0x1 hm hmcap hmp hpb0x1 hpe1x0 hratio hsf hwr
          · exact step0one20 badI hDeq hP hSeq hVeq ha haway1x0 hcf hdeq hep0 hff hg1c0x0 hg1c0x1 hh hm hmp hpb1x1 hratio hsf hwr hyy1
          · exact step0one21 badI hDeq hSeq hVeq ha haway1x0 hcf hdeq hep0 hff hg hg1c0x0 hg1c0x1 hh hmp hpb2x1 hpe1x0 hratio hsf hwp hwr hyy1
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0
      · exact step0one1 hH hg1c1x0 hnear0x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step0one22 badI hDeq hH hP hSeq hVeq ha hcf hdeq hg1c1x0 hg1c1x2 hloss hnear1x0 ho hpeq hres hsc0x1 hsf hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0one23 badI hDeq hSeq hVeq ha hcr0x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hlo hloss hmcap hnear1x0 hpeq hratio hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step0one24 badI hDeq hH hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step0one25 badI hDeq hH ha hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hlo hmcap hpe1x0 hsf hwr hyd hyy1
          · exact step0one5 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step0one6 badI hDeq hP hSeq hcf hff hg1c1x0 hg1c1x2 hh hloss hnear2x0 ho hpeq hres hsc0x1 hsf hyd hyy1
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0one7 badI hDeq hSeq hVeq hcr0x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hnear2x0 ho hpeq hratio hsc1x0 hsc1x1 hsf hwr hyd hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step0one24 badI hDeq hH hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step0one25 badI hDeq hH ha hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hlo hmcap hpe1x0 hsf hwr hyd hyy1
          · exact step0one5 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0
      · exact step0one9 hH hg1c2x0 hnear0x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step0one26 badI hDeq hH hP hVeq ha hcf hdeq hg1c2x0 hg1c2x2 hlo hloss hnear1x0 ho hpeq hres hsc0x1 hsf hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0one27 badI hDeq hH hVeq ha hcr0x0 hdeq hg1c2x0 hg1c2x2 hlo hloss hmcap hnear1x0 hpeq hres hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step0one28 badI hDeq hH hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step0one29 badI hDeq hH hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step0one13 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step0one14 badI hDeq hH hP hcf hdl hep0 hg1c2x0 hg1c2x2 hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0one15 badI hDeq hH hP hcf hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hnear2x0 ho hpeq hsc1x1 hsf hwr hyd hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step0one28 badI hDeq hH hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step0one29 badI hDeq hH hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo hmcap ho hpe1x0 hsf hwr hyd hyy1
          · exact step0one13 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd


private theorem step0zero0 {a h o g1 zd P wp m yy zz e2 k kr R x Vv sc ep chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (720) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 4 * az - zd ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hm : 0 ≤ m) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -11 ≤ a + zz + 4 * sc) (hsf : o = 2 * e2 + zz) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hP, hSeq, hVeq, ha, haway0x0, hcf, hdeq, hdl, hep0, hff, hg1c0x0, hg1c0x1, hh, hm, hratio, hres, hsf, hyy1]

private theorem step0zero1 {g1 H : ℤ} (hH : 32 ≤ H) (hg1c1x0 : g1 = H) (hnear0x0 : g1 = 0) : False := by
  linarith only [hH, hg1c1x0, hnear0x0]

private theorem step0zero2 {a o g1 zd P wp m zz e2 k loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (720) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hP : 0 ≤ P) (ha : 0 ≤ a) (haway0x0 : 4 * az - zd ≤ lg) (hcf : P = e2 + 2 * wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -11 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, ha, haway0x0, hcf, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hm, hnear1x0, ho, hpeq, hratio, hres, hsc0x1, hsf, hzd]

private theorem step0zero3 {a o g g1 zd wp m zz e2 th k loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (720) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (ha : 0 ≤ a) (haway0x0 : 4 * az - zd ≤ lg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg : 0 ≤ g) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -11 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, haway0x0, hcr0x0, hdl, hep0, hg, hg1c1x0, hg1c1x2, hloss, hmcap, hnear1x0, ho, hpeq, hratio, hres, hsc1x1, hsf, hwr, hzd]

private theorem step0zero4 {a o g1 yd zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (720) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 4 * az - zd ≤ lg) (hcr1x0 : wp = g1 + yd) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway0x0, hcr1x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hnear1x0, ho, hpeq, hratio, hsc1x1, hsf, hyd, hzd]

private theorem step0zero5 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (720) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hcr2x0, hcr2x1, hdl, hep0, hg1c1x0, hg1c1x2, hlo, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step0zero6 {o g1 yd P wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (720) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hP, hcf, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hm, hnear2x0, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step0zero7 {o g g1 yd zd P wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (720) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hP, hcf, hcr0x0, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hnear2x0, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step0zero8 {o g1 yd zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (720) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway0x0 : 4 * az - zd ≤ lg) (hcr1x0 : wp = g1 + yd) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway0x0, hcr1x0, hdeq, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hnear2x0, ho, hpeq, hratio, hsc1x1, hsf, hyd]

private theorem step0zero9 {g1 H : ℤ} (hH : 32 ≤ H) (hg1c2x0 : 2 * H ≤ g1) (hnear0x0 : g1 = 0) : False := by
  linarith only [hH, hg1c2x0, hnear0x0]

private theorem step0zero10 {a o g1 zd P wp m zz e2 k loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (720) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hP : 0 ≤ P) (ha : 0 ≤ a) (haway0x0 : 4 * az - zd ≤ lg) (hcf : P = e2 + 2 * wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -11 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, ha, haway0x0, hcf, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hm, hnear1x0, ho, hpeq, hratio, hres, hsc0x1, hsf, hzd]

private theorem step0zero11 {a o g g1 zd wp m zz e2 th k loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (720) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (ha : 0 ≤ a) (haway0x0 : 4 * az - zd ≤ lg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg : 0 ≤ g) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hres : -11 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, ha, haway0x0, hcr0x0, hdl, hep0, hg, hg1c2x0, hg1c2x2, hloss, hmcap, hnear1x0, ho, hpeq, hratio, hres, hsc1x1, hsf, hwr, hzd]

private theorem step0zero12 {a o g1 yd zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (720) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway0x0 : 4 * az - zd ≤ lg) (hcr1x0 : wp = g1 + yd) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, ha, haway0x0, hcr1x0, hdeq, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hnear1x0, ho, hpeq, hratio, hsc1x1, hsf, hyd, hzd]

private theorem step0zero13 {o g g1 yd zd wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (720) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hcr2x0, hcr2x1, hdl, hep0, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step0zero14 {o g1 yd P wp m zz e2 k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (720) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hP, hcf, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hm, hnear2x0, ho, hpeq, hsc0x1, hsf, hyd]

private theorem step0zero15 {o g g1 yd zd P wp m zz e2 th k loss R fw x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (720) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hP : 0 ≤ P) (hcf : P = e2 + 2 * wp) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, hcf, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hnear2x0, ho, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step0zero16 {o g1 yd zd wp m zz e2 th k kr loss R fw x Vv sc ep chg H az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (720) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway0x0 : 4 * az - zd ≤ lg) (hcr1x0 : wp = g1 + yd) (hdeq : k = 2 * kr) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear2x0 : 8 * (g1 + yd - wp) ≤ 8 * lg + H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hH, hSeq, hVeq, haway0x0, hcr1x0, hdeq, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hnear2x0, ho, hpeq, hratio, hsc1x1, hsf, hyd]

private theorem step0zero17 {a h o g1 zd P wp yy zz e2 k kr loss R fw x Vv sc chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (720) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway1x0 : zd - 4 * az ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hloss : loss = -(o + 2 * fw)) (hpeq : fw = wp + (R - g1)) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hP, hSeq, hVeq, ha, haway1x0, hcf, hdeq, hff, hg1c0x0, hg1c0x1, hh, hloss, hpeq, hratio, hsc0x1, hsf, hyy1]

private theorem step0zero18 {a h o g1 zd P wp m yy zz e2 k kr R x Vv sc ep chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (720) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : zd - 4 * az ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hm : 0 ≤ m) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hP, hSeq, hVeq, haway1x0, hcf, hdeq, hep0, hff, hg1c0x0, hg1c0x1, hh, hm, hpe0x1, hratio, hsf, hwp, hyy1]

private theorem step0zero19 {o g g1 zd P wp zz e2 k kr R x Vv sc pb chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (720) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : zd - 4 * az ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hmp : g - 1 - R - pb ≤ P) (ho : -1 ≤ o) (hpb0x1 : pb = 0) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, hSeq, hVeq, haway1x0, hcf, hdeq, hg, hg1c0x0, hg1c0x1, hmp, ho, hpb0x1, hratio, hsf]

private theorem step0zero20 {a h o g g1 zd P wp m yy zz e2 th k kr R x Vv sc ep pb chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (720) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (haway1x0 : zd - 4 * az ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hm : 0 ≤ m) (hmp : g - 1 - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hP, hSeq, hVeq, ha, haway1x0, hcf, hdeq, hep0, hff, hg1c0x0, hg1c0x1, hh, hm, hmp, hpb1x1, hratio, hsf, hwr, hyy1]

private theorem step0zero21 {h o g g1 zd P wp m zz e2 th k kr R x Vv sc ep pb chg az lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (720) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hVeq : Vv = kr - 2 * x) (haway1x0 : zd - 4 * az ≤ lg) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : -1 ≤ h) (hm : 0 ≤ m) (hmp : g - 1 - R - pb ≤ P) (ho : -1 ≤ o) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hP, hSeq, hVeq, haway1x0, hcf, hdeq, hep0, hg1c0x0, hg1c0x1, hh, hm, hmp, ho, hpb2x1, hratio, hsf, hwr]

private theorem step0zero22 {a o g1 zd P wp zz e2 k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (720) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hres : -11 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hP, hVeq, ha, hcf, hdeq, hg1c1x0, hg1c1x2, hlo, hloss, hnear1x0, ho, hpeq, hres, hsc0x1, hsf, hzd]

private theorem step0zero23 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (720) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = H) (hg1c1x2 : zz = 1) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (hpeq : fw = wp + (R - g1)) (hres : -11 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hVeq, ha, hcr0x0, hdeq, hg1c1x0, hg1c1x2, hlo, hloss, hmcap, hnear1x0, hpeq, hres, hsc1x1, hsf, hwr, hzd]

private theorem step0zero24 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (720) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 8 * lg) (ho : -1 ≤ o) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step0zero25 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (720) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (ha : 0 ≤ a) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = H) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 8 * lg) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c1x0, hg1c1x1, hg1c1x2, hh, hlo, hmcap, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem step0zero26 {a o g1 zd P wp zz e2 k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (720) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hP : 0 ≤ P) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hdeq : k = 2 * kr) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (ho : -1 ≤ o) (hpeq : fw = wp + (R - g1)) (hres : -11 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hP, hVeq, ha, hcf, hdeq, hg1c2x0, hg1c2x2, hlo, hloss, hnear1x0, ho, hpeq, hres, hsc0x1, hsf, hzd]

private theorem step0zero27 {a o g g1 zd wp m zz e2 th k kr loss R fw x Vv sc chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (720) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hVeq : Vv = kr - 2 * x) (ha : 0 ≤ a) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x2 : zz = 1) (hlo : -H ≤ 8 * lg) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hnear1x0 : 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H) (hpeq : fw = wp + (R - g1)) (hres : -11 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hH, hVeq, ha, hcr0x0, hdeq, hg1c2x0, hg1c2x2, hlo, hloss, hmcap, hnear1x0, hpeq, hres, hsc1x1, hsf, hwr, hzd]

private theorem step0zero28 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (720) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 8 * lg) (ho : -1 ≤ o) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, ho, hpe0x1, hsc1x0, hsf, hwr, hyd, hyy1]

private theorem step0zero29 {a h o g g1 yd zd wp m yy zz e2 th k R x ep chg H lg : ℤ} (badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (720) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R)) (hDeq : x = e2 + wp) (hH : 32 ≤ H) (ha : 0 ≤ a) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 2 * H ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hh : -1 ≤ h) (hlo : -H ≤ 8 * lg) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hH, ha, hcr1x0, hcr1x1, hdl, hep0, hff, hg1c2x0, hg1c2x1, hg1c2x2, hh, hlo, hmcap, hpe1x0, hsf, hwr, hyd, hyy1]

private theorem leaf0_zero_int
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
    (hres : -11 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 32 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (lg : ℤ) (hlo : -H ≤ 8 * lg)
    (haway : 4 * az - zd ≤ lg ∨ zd - 4 * az ≤ lg)
    (hnear : g1 = 0 ∨ 8 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ 8 * lg + H ∨ 8 * (g1 + yd - wp) ≤ 8 * lg + H) :
    120 * (g1 - R) ≤ 52 * k + 584 * x + 104 * zz + 0 * chg + (720) + 104 * lg - 91 * g1 := by
  by_contra! bad
  have badI : 52 * k + 584 * x + 104 * zz + 0 * chg + (720) + 104 * lg - 91 * g1 + 1 ≤ 120 * (g1 - R) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; omega
  rcases haway with haway0x0 | haway1x0
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · exact step0zero0 badI hDeq hP hSeq hVeq ha haway0x0 hcf hdeq hdl hep0 hff hg1c0x0 hg1c0x1 hh hm hratio hres hsf hyy1
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0
      · exact step0zero1 hH hg1c1x0 hnear0x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step0zero2 badI hDeq hH hP ha haway0x0 hcf hdl hep0 hg1c1x0 hg1c1x2 hloss hm hnear1x0 ho hpeq hratio hres hsc0x1 hsf hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0zero3 badI hDeq hH ha haway0x0 hcr0x0 hdl hep0 hg hg1c1x0 hg1c1x2 hloss hmcap hnear1x0 ho hpeq hratio hres hsc1x1 hsf hwr hzd
          · exact step0zero4 badI hDeq hH hSeq hVeq ha haway0x0 hcr1x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hnear1x0 ho hpeq hratio hsc1x1 hsf hyd hzd
          · exact step0zero5 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step0zero6 badI hDeq hP hcf hdl hep0 hg1c1x0 hg1c1x2 hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0zero7 badI hDeq hP hcf hcr0x0 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hnear2x0 ho hpeq hsc1x1 hsf hwr hyd hzd
          · exact step0zero8 badI hDeq hH hSeq hVeq haway0x0 hcr1x0 hdeq hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hnear2x0 ho hpeq hratio hsc1x1 hsf hyd
          · exact step0zero5 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0
      · exact step0zero9 hH hg1c2x0 hnear0x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step0zero10 badI hDeq hH hP ha haway0x0 hcf hdl hep0 hg1c2x0 hg1c2x2 hloss hm hnear1x0 ho hpeq hratio hres hsc0x1 hsf hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0zero11 badI hDeq hH ha haway0x0 hcr0x0 hdl hep0 hg hg1c2x0 hg1c2x2 hloss hmcap hnear1x0 ho hpeq hratio hres hsc1x1 hsf hwr hzd
          · exact step0zero12 badI hDeq hH hSeq hVeq ha haway0x0 hcr1x0 hdeq hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hnear1x0 ho hpeq hratio hsc1x1 hsf hyd hzd
          · exact step0zero13 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step0zero14 badI hDeq hH hP hcf hdl hep0 hg1c2x0 hg1c2x2 hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0zero15 badI hDeq hH hP hcf hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hnear2x0 ho hpeq hsc1x1 hsf hwr hyd hzd
          · exact step0zero16 badI hDeq hH hSeq hVeq haway0x0 hcr1x0 hdeq hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hnear2x0 ho hpeq hratio hsc1x1 hsf hyd
          · exact step0zero13 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step0zero17 badI hDeq hP hSeq hVeq ha haway1x0 hcf hdeq hff hg1c0x0 hg1c0x1 hh hloss hpeq hratio hsc0x1 hsf hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step0zero18 badI hDeq hP hSeq hVeq haway1x0 hcf hdeq hep0 hff hg1c0x0 hg1c0x1 hh hm hpe0x1 hratio hsf hwp hyy1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step0zero19 badI hDeq hP hSeq hVeq haway1x0 hcf hdeq hg hg1c0x0 hg1c0x1 hmp ho hpb0x1 hratio hsf
          · exact step0zero20 badI hDeq hP hSeq hVeq ha haway1x0 hcf hdeq hep0 hff hg1c0x0 hg1c0x1 hh hm hmp hpb1x1 hratio hsf hwr hyy1
          · exact step0zero21 badI hDeq hP hSeq hVeq haway1x0 hcf hdeq hep0 hg1c0x0 hg1c0x1 hh hm hmp ho hpb2x1 hratio hsf hwr
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0
      · exact step0zero1 hH hg1c1x0 hnear0x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step0zero22 badI hDeq hP hVeq ha hcf hdeq hg1c1x0 hg1c1x2 hlo hloss hnear1x0 ho hpeq hres hsc0x1 hsf hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0zero23 badI hDeq hVeq ha hcr0x0 hdeq hg1c1x0 hg1c1x2 hlo hloss hmcap hnear1x0 hpeq hres hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step0zero24 badI hDeq hH hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step0zero25 badI hDeq hH ha hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hlo hmcap hpe1x0 hsf hwr hyd hyy1
          · exact step0zero5 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step0zero6 badI hDeq hP hcf hdl hep0 hg1c1x0 hg1c1x2 hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0zero7 badI hDeq hP hcf hcr0x0 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hnear2x0 ho hpeq hsc1x1 hsf hwr hyd hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step0zero24 badI hDeq hH hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step0zero25 badI hDeq hH ha hcr1x0 hcr1x1 hdl hep0 hff hg1c1x0 hg1c1x1 hg1c1x2 hh hlo hmcap hpe1x0 hsf hwr hyd hyy1
          · exact step0zero5 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
    · rcases hnear with hnear0x0 | hnear1x0 | hnear2x0
      · exact step0zero9 hH hg1c2x0 hnear0x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step0zero26 badI hDeq hH hP hVeq ha hcf hdeq hg1c2x0 hg1c2x2 hlo hloss hnear1x0 ho hpeq hres hsc0x1 hsf hzd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0zero27 badI hDeq hH hVeq ha hcr0x0 hdeq hg1c2x0 hg1c2x2 hlo hloss hmcap hnear1x0 hpeq hres hsc1x1 hsf hwr hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step0zero28 badI hDeq hH hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step0zero29 badI hDeq hH ha hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo hmcap hpe1x0 hsf hwr hyd hyy1
          · exact step0zero13 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact step0zero14 badI hDeq hH hP hcf hdl hep0 hg1c2x0 hg1c2x2 hloss hm hnear2x0 ho hpeq hsc0x1 hsf hyd
        · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
          · exact step0zero15 badI hDeq hH hP hcf hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hnear2x0 ho hpeq hsc1x1 hsf hwr hyd hzd
          · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
            · exact step0zero28 badI hDeq hH hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo ho hpe0x1 hsc1x0 hsf hwr hyd hyy1
            · exact step0zero29 badI hDeq hH ha hcr1x0 hcr1x1 hdl hep0 hff hg1c2x0 hg1c2x1 hg1c2x2 hh hlo hmcap hpe1x0 hsf hwr hyd hyy1
          · exact step0zero13 badI hDeq hH hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hlo hloss hmcap ho hpeq hsc1x1 hsf hwr hyd hzd

theorem TerminalPointRows.powerStep6416_0 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (az orderH charge : ℤ) (hH : 32 ≤ orderH)
    (ratioOrder : 4 * az = n.secondDenominator + 4 * n.terminalDenominator +
      3 * n.terminalVOrder - n.resultantDirection - n.finalSource)
    (chargeNonnegative : 0 ≤ charge) (chargeLower : n.secondNumerator - orderH ≤ charge)
    (g1ZeroOrH : n.secondNumerator ≤ 0 ∨ orderH ≤ n.secondNumerator)
    (g1HOr2H : n.secondNumerator ≤ orderH ∨ 2 * orderH ≤ n.secondNumerator)
    (lg : ℤ) (hlo : -orderH ≤ 8 * lg)
    (haway : 4 * az - n.secondDenominator ≤ lg ∨ n.secondDenominator - 4 * az ≤ lg)
    (hnear : n.secondNumerator = 0 ∨ 8 * n.logFirst ≤ 8 * lg + orderH ∨ 8 * n.logSecond ≤ 8 * lg + orderH) :
    120 * (n.secondNumerator - n.firstDirection) ≤
      52 * n.determinant + 584 * n.terminalDenominator + 104 * n.finalSource + 0 * charge + k.lossPowerBonus6416_0 + 104 * lg - 91 * n.secondNumerator := by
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossPowerBonus6416_0, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := leaf0_exterior_int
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
       charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_ext rfl) lg hlo haway hnear
    linarith only [hgoal]
  | high =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossPowerBonus6416_0, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := leaf0_high_int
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
      (by have := data.high_resultant rfl (Or.inl rfl); omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) lg hlo haway hnear
    linarith only [hgoal]
  | exception =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossPowerBonus6416_0, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := leaf0_exception_int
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
      (by have := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) lg hlo haway hnear
    linarith only [hgoal]
  | three =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossPowerBonus6416_0, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := leaf0_three_int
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
      (by have := data.three_resultant rfl; omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) lg hlo haway hnear
    linarith only [hgoal]
  | one =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossPowerBonus6416_0, mul_one] at hsc hpe hpb ⊢
    have hgoal := leaf0_one_int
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
      (by have := data.one_resultant rfl; omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) lg hlo haway hnear
    linarith only [hgoal]
  | zero =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossPowerBonus6416_0, mul_one] at hsc hpe hpb ⊢
    have hgoal := leaf0_zero_int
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
      (by have := data.zero_resultant rfl; omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) lg hlo haway hnear
    linarith only [hgoal]

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index

noncomputable def terminalLossPowerBonus6416_0 (D : KerD45Data) (x : L) : ℤ :=
  -456 * alphaThreeCredit D x + 256 * terminalSiteCredit (fun i => D.k i = 1) x +
    720 * terminalSiteCredit (fun i => D.k i = 0) x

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

theorem terminalLossPowerBonus6416_0_sum (D : KerD45Data) (cap : ∀ i, D.k i ≤ 3) (s : Finset L)
    (ht : alphaThreeSites D ⊆ s)
    (ho : terminalMarkedSites (fun i => D.k i = 1) ⊆ s)
    (hz : terminalMarkedSites (fun i => D.k i = 0) ⊆ s) :
    (∑ x ∈ s, terminalLossPowerBonus6416_0 D x) =
      -456 * (D.n3 : ℤ) + 256 * (D.n1 : ℤ) + 720 * (D.n0 : ℤ) := by
  unfold terminalLossPowerBonus6416_0
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_three_credit D cap s ht, sum_terminalSiteCredit _ _ ho, sum_terminalSiteCredit _ _ hz,
    one_card_lossI, zero_card_lossI]

theorem site_lossPowerBonus6416_0 {D : KerD45Data} {z : L} {k : TerminalSiteKind}
    (atSite : TerminalSiteAt D z k) :
    k.lossPowerBonus6416_0 = terminalLossPowerBonus6416_0 D z := by
  have t := atSite.site_values.2.2
  unfold terminalLossPowerBonus6416_0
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

